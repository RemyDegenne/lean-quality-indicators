module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Alexopoulos, Bryn Davies,
   "Topologically protected modes in dispersive materials: the case of undamped systems",
   arXiv:2311.05998, https://arxiv.org/abs/2311.05998. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05998.Defs
public import Papers.arxiv_2311_05998.PermittivityPerturbation
public import Papers.arxiv_2311_05998.TransferAsymptotics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetry Perturbations, Drude Dispersion, and Five-Particle Unit Cells

This module formalizes Section 6.1.2 and Section 6.2
(`\label{def:ex:permittivity}`, eqs. `(6.7)`–`(6.11)`) of Alexopoulos and
Davies (`arXiv:2311.05998`); Section 6.1.1, Theorem 6.1, and Lemma 6.2 are formalized in
`Papers.arxiv_2311_05998.PermittivityPerturbation`.

1. **Position / symmetry perturbations (`\label{subsubsection:theory:pos_pert}`,
   `\eqref{eq:sigma:upper_bound}`)**: zero-perturbation identity
   (`posPerturbedCellA_zero`, `posPerturbedCellB_zero`), unit-cell length preservation
   (`posPerturbedCellA_totalLength`, `posPerturbedCellB_totalLength`), nonnegativity under
   `\eqref{eq:sigma:upper_bound}` (`posPerturbedCellA_nonneg`, `posPerturbedCellB_nonneg`), joint
   `(σ, ω)` continuity and `σ → 0` convergence of cell transfer matrices
   (`continuousAt_fluxSegmentMatrix_triple`, `continuousAt_cellFluxTransferMatrix`,
   `continuousAt_posPerturbedCellA_cellFluxTransferMatrix`,
   `continuousAt_posPerturbedCellA_reverse_cellFluxTransferMatrix`,
   `continuousAt_posPerturbedCellB_cellFluxTransferMatrix`,
   `tendsto_posPerturbedCellA_cellFluxTransferMatrix`,
   `tendsto_posPerturbedCellB_cellFluxTransferMatrix`), interface-mode root, cell-state, and
   interior-segment convergence (`tendsto_pos_perturbed_mode`,
   `tendsto_pos_perturbed_mode_of_impedance`, `tendsto_pos_perturbed_flux_state`,
   `tendsto_pos_perturbed_mode_in_segment`).
2. **Drude permittivity and five-particle unit cells (`\label{def:ex:permittivity}`, eqs.
`(6.7)`–`(6.11)`)**: pole avoidance, frequency monotonicity of
   `drudePermittivity`, monotonicity preservation for `f(ω) = -1 / ω²` versus breakdown for
   `f(ω) = 1 / ω²`, mirror symmetry and unit-length invariance in five-particle cells, and
   nonnegativity of `posPerturbedCellA`/`posPerturbedCellB` for `0 ≤ σ ≤ θ₂`.
3. **Non-vacuity witnesses**: joint instantiation of the five-particle Drude system (`θ₁ = 0.1`,
   `θ₂ = 0.15`, `μ = 0.25`) and of `tendsto_pos_perturbed_mode_of_impedance`.

## Main results

* `Papers.arxiv_2311_05998.posPerturbedCellA_zero`
* `Papers.arxiv_2311_05998.posPerturbedCellB_zero`
* `Papers.arxiv_2311_05998.posPerturbedCellA_totalLength`
* `Papers.arxiv_2311_05998.posPerturbedCellB_totalLength`
* `Papers.arxiv_2311_05998.posPerturbedCellA_nonneg`
* `Papers.arxiv_2311_05998.posPerturbedCellB_nonneg`
* `Papers.arxiv_2311_05998.continuousAt_fluxSegmentMatrix_triple`
* `Papers.arxiv_2311_05998.continuousAt_cellFluxTransferMatrix`
* `Papers.arxiv_2311_05998.continuousAt_posPerturbedCellA_cellFluxTransferMatrix`
* `Papers.arxiv_2311_05998.continuousAt_posPerturbedCellA_reverse_cellFluxTransferMatrix`
* `Papers.arxiv_2311_05998.continuousAt_posPerturbedCellB_cellFluxTransferMatrix`
* `Papers.arxiv_2311_05998.tendsto_posPerturbedCellA_cellFluxTransferMatrix`
* `Papers.arxiv_2311_05998.tendsto_posPerturbedCellB_cellFluxTransferMatrix`
* `Papers.arxiv_2311_05998.tendsto_pos_perturbed_mode`
* `Papers.arxiv_2311_05998.tendsto_pos_perturbed_mode_of_impedance`
* `Papers.arxiv_2311_05998.tendsto_pos_perturbed_flux_state`
* `Papers.arxiv_2311_05998.tendsto_pos_perturbed_mode_in_segment`
* `Papers.arxiv_2311_05998.drudePermittivity_denom_ne_zero`
* `Papers.arxiv_2311_05998.hasDerivAt_drudePermittivity`
* `Papers.arxiv_2311_05998.deriv_drudePermittivity_nonneg`
* `Papers.arxiv_2311_05998.hasDerivAt_pertResp`
* `Papers.arxiv_2311_05998.deriv_drude_plus_pertResp_nonneg`
* `Papers.arxiv_2311_05998.hasDerivAt_pertDisresp`
* `Papers.arxiv_2311_05998.deriv_drude_plus_pertDisresp_neg_of_large`
* `Papers.arxiv_2311_05998.fiveParticleCellA_isSymmetric`
* `Papers.arxiv_2311_05998.fiveParticleCellB_isSymmetric`
* `Papers.arxiv_2311_05998.fiveParticleCellA_totalLength`
* `Papers.arxiv_2311_05998.fiveParticleCellB_totalLength`
* `Papers.arxiv_2311_05998.fiveParticleCellA_posPerturbed_not_isSymmetric`
* `Papers.arxiv_2311_05998.fiveParticleCellB_posPerturbed_not_isSymmetric`
* `Papers.arxiv_2311_05998.fiveParticleCell_posPerturbed_nonneg_of_le_theta2`
* `Papers.arxiv_2311_05998.nonvacuity_drude_fiveParticle_posPerturbed_cellTransfer`
* `Papers.arxiv_2311_05998.nonvacuity_tendsto_pos_perturbed_mode_of_impedance`

## References

- `main.tex` (`\label{section:TP}`,
  Section 6.2.2).
-/

public section

open Filter Matrix Set
open scoped Topology

namespace Papers.arxiv_2311_05998

/-! ### Section 6.1.2: Position / Symmetry Perturbations and Lemma 6.3 -/

/-- At `σ = 0`, `posPerturbedCellA c 0` coincides with the unperturbed cell `c`. -/
@[simp]
theorem posPerturbedCellA_zero {N : ℕ} (c : LayeredCell N) :
    posPerturbedCellA c 0 = c := by
  ext i <;> simp

/-- At `σ = 0`, `posPerturbedCellB c 0` coincides with the unperturbed cell `c`. -/
@[simp]
theorem posPerturbedCellB_zero {N : ℕ} (c : LayeredCell N) :
    posPerturbedCellB c 0 = c := by
  ext i <;> simp

private theorem sum_update_pair_cancel {N : ℕ} (f : Fin (N + 1) → ℝ)
    (a b : Fin (N + 1)) (hab : a ≠ b) (σ : ℝ) :
    ∑ i : Fin (N + 1), (if i = a then f i + σ else if i = b then f i - σ else f i) =
      ∑ i : Fin (N + 1), f i := by
  have hterm : ∀ i : Fin (N + 1),
      (if i = a then f i + σ else if i = b then f i - σ else f i) =
        f i + ((if i = a then σ else 0) - (if i = b then σ else 0)) := by
    intro i
    by_cases ha : i = a
    · subst ha
      simp [hab]
    · by_cases hb : i = b
      · subst hb
        simp [hab.symm, sub_eq_add_neg]
      · simp [ha, hb]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- For `2 ≤ N`, the position perturbation `posPerturbedCellA` preserves total unit-cell length:
`(posPerturbedCellA c σ).totalLength = c.totalLength`. -/
theorem posPerturbedCellA_totalLength {N : ℕ} (hN : 2 ≤ N) (c : LayeredCell N) (σ : ℝ) :
    (posPerturbedCellA c σ).totalLength = c.totalLength := by
  let lastIdx : Fin (N + 1) := Fin.last N
  let midIdx : Fin (N + 1) := ⟨(N + 2) / 2 - 1, by omega⟩
  have hne : lastIdx ≠ midIdx := by
    intro h
    have hval : lastIdx.val = midIdx.val := congr_arg Fin.val h
    simp only [lastIdx, midIdx, Fin.val_last] at hval
    omega
  have hfn : (posPerturbedCellA c σ).lengths₁ =
      fun i ↦ if i = lastIdx then c.lengths₁ i + σ
        else if i = midIdx then c.lengths₁ i - σ else c.lengths₁ i := by
    ext i
    rw [posPerturbedCellA_lengths₁]
    have hmid_iff : (i.val = (N + 2) / 2 - 1) ↔ i = midIdx :=
      ⟨fun hv ↦ Fin.ext hv, fun h ↦ congr_arg Fin.val h⟩
    simp only [hmid_iff, lastIdx]
  simp only [LayeredCell.totalLength_def, posPerturbedCellA_lengths₂]
  rw [hfn, sum_update_pair_cancel c.lengths₁ lastIdx midIdx hne σ]

/-- For `2 ≤ N`, the position perturbation `posPerturbedCellB` preserves total unit-cell length:
`(posPerturbedCellB c σ).totalLength = c.totalLength`. -/
theorem posPerturbedCellB_totalLength {N : ℕ} (hN : 2 ≤ N) (c : LayeredCell N) (σ : ℝ) :
    (posPerturbedCellB c σ).totalLength = c.totalLength := by
  let firstIdx : Fin (N + 1) := ⟨0, by omega⟩
  let midIdx : Fin (N + 1) := ⟨(N + 2) / 2 - 1, by omega⟩
  have hne : firstIdx ≠ midIdx := by
    intro h
    have hval : firstIdx.val = midIdx.val := congr_arg Fin.val h
    simp only [firstIdx, midIdx] at hval
    omega
  have hfn : (posPerturbedCellB c σ).lengths₁ =
      fun i ↦ if i = firstIdx then c.lengths₁ i + (-σ)
        else if i = midIdx then c.lengths₁ i - (-σ) else c.lengths₁ i := by
    ext i
    rw [posPerturbedCellB_lengths₁]
    have hfirst_iff : (i.val = 0) ↔ i = firstIdx :=
      ⟨fun hv ↦ Fin.ext hv, fun h ↦ congr_arg Fin.val h⟩
    have hmid_iff : (i.val = (N + 2) / 2 - 1) ↔ i = midIdx :=
      ⟨fun hv ↦ Fin.ext hv, fun h ↦ congr_arg Fin.val h⟩
    simp only [hfirst_iff, hmid_iff, sub_eq_add_neg, neg_neg]
  simp only [LayeredCell.totalLength_def, posPerturbedCellB_lengths₂]
  rw [hfn, sum_update_pair_cancel c.lengths₁ firstIdx midIdx hne (-σ)]

/-- Under the bound `\eqref{eq:sigma:upper_bound}` (`0 ≤ σ ≤ min |D^{[1]}_1| |D^{[1]}_{(N+2)/2}|`),
all layer lengths in `posPerturbedCellA c σ` remain nonnegative. -/
theorem posPerturbedCellA_nonneg {N : ℕ} (hN : 2 ≤ N) (c : LayeredCell N) {σ : ℝ}
    (h1 : ∀ i, 0 ≤ c.lengths₁ i) (h2 : ∀ j, 0 ≤ c.lengths₂ j)
    (hσ_nonneg : 0 ≤ σ)
    (hσ_bound : σ ≤ min (c.lengths₁ 0) (c.lengths₁ ⟨(N + 2) / 2 - 1, by omega⟩)) :
    (∀ i, 0 ≤ (posPerturbedCellA c σ).lengths₁ i) ∧
      (∀ j, 0 ≤ (posPerturbedCellA c σ).lengths₂ j) := by
  refine ⟨fun i ↦ ?_, by simpa using h2⟩
  rw [posPerturbedCellA_lengths₁]
  split_ifs with hlast hmid
  · linarith [h1 i]
  · have hi : i = ⟨(N + 2) / 2 - 1, by omega⟩ := Fin.ext hmid
    rw [hi]
    linarith [le_trans hσ_bound (min_le_right _ _)]
  · exact h1 i

/-- Under the bound `\eqref{eq:sigma:upper_bound}` (`0 ≤ σ ≤ min |D^{[1]}_1| |D^{[1]}_{(N+2)/2}|`),
all layer lengths in `posPerturbedCellB c σ` remain nonnegative. -/
theorem posPerturbedCellB_nonneg {N : ℕ} (hN : 2 ≤ N) (c : LayeredCell N) {σ : ℝ}
    (h1 : ∀ i, 0 ≤ c.lengths₁ i) (h2 : ∀ j, 0 ≤ c.lengths₂ j)
    (hσ_nonneg : 0 ≤ σ)
    (hσ_bound : σ ≤ min (c.lengths₁ 0) (c.lengths₁ ⟨(N + 2) / 2 - 1, by omega⟩)) :
    (∀ i, 0 ≤ (posPerturbedCellB c σ).lengths₁ i) ∧
      (∀ j, 0 ≤ (posPerturbedCellB c σ).lengths₂ j) := by
  refine ⟨fun i ↦ ?_, by simpa using h2⟩
  rw [posPerturbedCellB_lengths₁]
  split_ifs with hfirst hmid
  · have hi : i = 0 := Fin.ext hfirst
    rw [hi]
    linarith [le_trans hσ_bound (min_le_left _ _)]
  · linarith [h1 i]
  · exact h1 i

private theorem continuous_fluxSegmentMatrix_length (ε k : ℝ) :
    Continuous (fun l : ℝ ↦ fluxSegmentMatrix l ε k) := by
  simp_rw [fluxSegmentMatrix_def, mat2_def]
  change Continuous (fun l : ℝ ↦ fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos (k * l) else ε * Real.sin (k * l) / k)
    else (if j = 0 then -(k / ε) * Real.sin (k * l) else Real.cos (k * l)))
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte] <;> fun_prop

private theorem continuous_posPerturbedCellA_lengths₁ {N : ℕ} (c : LayeredCell N)
    (i : Fin (N + 1)) :
    Continuous (fun σ : ℝ ↦ (posPerturbedCellA c σ).lengths₁ i) := by
  simp_rw [posPerturbedCellA_lengths₁]
  split_ifs <;> fun_prop

private theorem continuous_posPerturbedCellB_lengths₁ {N : ℕ} (c : LayeredCell N)
    (i : Fin (N + 1)) :
    Continuous (fun σ : ℝ ↦ (posPerturbedCellB c σ).lengths₁ i) := by
  simp_rw [posPerturbedCellB_lengths₁]
  split_ifs <;> fun_prop

private theorem continuous_layers_rev_prod {N : ℕ} (c : ℝ → LayeredCell N)
    (h1 : ∀ i, Continuous (fun σ ↦ (c σ).lengths₁ i))
    (h2 : ∀ j, Continuous (fun σ ↦ (c σ).lengths₂ j))
    (ε₁ ε₂ k₁ k₂ : ℝ) (L : List (Fin N)) :
    Continuous (fun σ ↦
      ((L.flatMap fun j ↦
          [((c σ).lengths₁ j.castSucc, true), ((c σ).lengths₂ j, false)]).reverse.map
        fun p ↦ if p.2 then fluxSegmentMatrix p.1 ε₁ k₁
          else fluxSegmentMatrix p.1 ε₂ k₂).prod) := by
  induction L with
  | nil => simp [continuous_const]
  | cons j js ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.reverse_cons,
      List.append_assoc, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ↓reduceIte, Bool.false_eq_true]
    have hc1 : Continuous (fun σ ↦ fluxSegmentMatrix ((c σ).lengths₁ j.castSucc) ε₁ k₁) :=
      (continuous_fluxSegmentMatrix_length ε₁ k₁).comp (h1 j.castSucc)
    have hc2 : Continuous (fun σ ↦ fluxSegmentMatrix ((c σ).lengths₂ j) ε₂ k₂) :=
      (continuous_fluxSegmentMatrix_length ε₂ k₂).comp (h2 j)
    exact ih.mul (hc2.mul hc1)

private theorem continuous_cellFluxTransferMatrix {N : ℕ} (c : ℝ → LayeredCell N)
    (h1 : ∀ i, Continuous (fun σ ↦ (c σ).lengths₁ i))
    (h2 : ∀ j, Continuous (fun σ ↦ (c σ).lengths₂ j))
    (ε₁ ε₂ k₁ k₂ : ℝ) :
    Continuous (fun σ ↦ (c σ).cellFluxTransferMatrix ε₁ ε₂ k₁ k₂) := by
  have hprefix := continuous_layers_rev_prod c h1 h2 ε₁ ε₂ k₁ k₂ (List.finRange N)
  have hlast : Continuous (fun σ ↦ fluxSegmentMatrix ((c σ).lengths₁ (Fin.last N)) ε₁ k₁) :=
    (continuous_fluxSegmentMatrix_length ε₁ k₁).comp (h1 (Fin.last N))
  have heq : (fun σ ↦ (c σ).cellFluxTransferMatrix ε₁ ε₂ k₁ k₂) =
      fun σ ↦ fluxSegmentMatrix ((c σ).lengths₁ (Fin.last N)) ε₁ k₁ *
        (((List.finRange N).flatMap fun j ↦
          [((c σ).lengths₁ j.castSucc, true), ((c σ).lengths₂ j, false)]).reverse.map
            (fun p ↦ if p.2 then fluxSegmentMatrix p.1 ε₁ k₁
              else fluxSegmentMatrix p.1 ε₂ k₂)).prod := by
    ext σ
    simp [LayeredCell.cellFluxTransferMatrix_def, LayeredCell.layers_def]
  rw [heq]
  exact hlast.mul hprefix

/-- Joint continuity of `fluxSegmentMatrix l ε k` in `(l, ε, k)` whenever `ε₀ ≠ 0` and `k₀ ≠ 0`. -/
theorem continuousAt_fluxSegmentMatrix_triple {l₀ ε₀ k₀ : ℝ} (hε₀ : ε₀ ≠ 0) (hk₀ : k₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ fluxSegmentMatrix p.1 p.2.1 p.2.2) (l₀, ε₀, k₀) := by
  simp_rw [fluxSegmentMatrix_def, mat2_def]
  change ContinuousAt (fun p : ℝ × ℝ × ℝ ↦ fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then Real.cos (p.2.2 * p.1)
      else p.2.1 * Real.sin (p.2.2 * p.1) / p.2.2)
    else (if j = 0 then -(p.2.2 / p.2.1) * Real.sin (p.2.2 * p.1)
      else Real.cos (p.2.2 * p.1))) (l₀, ε₀, k₀)
  rw [continuousAt_pi]; intro i; rw [continuousAt_pi]; intro j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceIte]
  · fun_prop
  · fun_prop (disch := assumption)
  · fun_prop (disch := assumption)
  · fun_prop

private theorem continuousAt_layers_rev_prod {N : ℕ} {α : Type*} [TopologicalSpace α]
    {a₀ : α} {c : α → LayeredCell N} {ε₁ ε₂ k₁ k₂ : α → ℝ}
    (h1 : ∀ i, ContinuousAt (fun a ↦ (c a).lengths₁ i) a₀)
    (h2 : ∀ j, ContinuousAt (fun a ↦ (c a).lengths₂ j) a₀)
    (hε₁_cont : ContinuousAt ε₁ a₀) (hε₂_cont : ContinuousAt ε₂ a₀)
    (hk₁_cont : ContinuousAt k₁ a₀) (hk₂_cont : ContinuousAt k₂ a₀)
    (hε₁_ne : ε₁ a₀ ≠ 0) (hε₂_ne : ε₂ a₀ ≠ 0) (hk₁_ne : k₁ a₀ ≠ 0) (hk₂_ne : k₂ a₀ ≠ 0)
    (L : List (Fin N)) :
    ContinuousAt (fun a ↦
      ((L.flatMap fun j ↦
          [((c a).lengths₁ j.castSucc, true), ((c a).lengths₂ j, false)]).reverse.map
        fun p ↦ if p.2 then fluxSegmentMatrix p.1 (ε₁ a) (k₁ a)
          else fluxSegmentMatrix p.1 (ε₂ a) (k₂ a)).prod) a₀ := by
  induction L with
  | nil => simp [continuousAt_const]
  | cons j js ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.reverse_cons,
      List.append_assoc, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, ↓reduceIte, Bool.false_eq_true]
    have hc1 : ContinuousAt (fun a ↦
        fluxSegmentMatrix ((c a).lengths₁ j.castSucc) (ε₁ a) (k₁ a)) a₀ :=
      (continuousAt_fluxSegmentMatrix_triple hε₁_ne hk₁_ne).comp_of_eq
        ((h1 j.castSucc).prodMk (hε₁_cont.prodMk hk₁_cont)) rfl
    have hc2 : ContinuousAt (fun a ↦
        fluxSegmentMatrix ((c a).lengths₂ j) (ε₂ a) (k₂ a)) a₀ :=
      (continuousAt_fluxSegmentMatrix_triple hε₂_ne hk₂_ne).comp_of_eq
        ((h2 j).prodMk (hε₂_cont.prodMk hk₂_cont)) rfl
    exact ih.mul (hc2.mul hc1)

/-- Joint continuity of `LayeredCell.cellFluxTransferMatrix` whenever particle lengths,
permittivities, and wavenumbers depend continuously on a parameter `a` and permittivities and
wavenumbers are nonzero at `a₀`. -/
theorem continuousAt_cellFluxTransferMatrix {N : ℕ} {α : Type*} [TopologicalSpace α]
    {a₀ : α} {c : α → LayeredCell N} {ε₁ ε₂ k₁ k₂ : α → ℝ}
    (h1 : ∀ i : Fin (N + 1), ContinuousAt (fun a ↦ (c a).lengths₁ i) a₀)
    (h2 : ∀ j : Fin N, ContinuousAt (fun a ↦ (c a).lengths₂ j) a₀)
    (hε₁_cont : ContinuousAt ε₁ a₀) (hε₂_cont : ContinuousAt ε₂ a₀)
    (hk₁_cont : ContinuousAt k₁ a₀) (hk₂_cont : ContinuousAt k₂ a₀)
    (hε₁_ne : ε₁ a₀ ≠ 0) (hε₂_ne : ε₂ a₀ ≠ 0) (hk₁_ne : k₁ a₀ ≠ 0) (hk₂_ne : k₂ a₀ ≠ 0) :
    ContinuousAt (fun a ↦ (c a).cellFluxTransferMatrix (ε₁ a) (ε₂ a) (k₁ a) (k₂ a)) a₀ := by
  have hprefix := continuousAt_layers_rev_prod h1 h2 hε₁_cont hε₂_cont hk₁_cont hk₂_cont
    hε₁_ne hε₂_ne hk₁_ne hk₂_ne (List.finRange N)
  have hlast : ContinuousAt (fun a ↦
      fluxSegmentMatrix ((c a).lengths₁ (Fin.last N)) (ε₁ a) (k₁ a)) a₀ :=
    (continuousAt_fluxSegmentMatrix_triple hε₁_ne hk₁_ne).comp_of_eq
      ((h1 (Fin.last N)).prodMk (hε₁_cont.prodMk hk₁_cont)) rfl
  have heq : (fun a ↦ (c a).cellFluxTransferMatrix (ε₁ a) (ε₂ a) (k₁ a) (k₂ a)) =
      fun a ↦ fluxSegmentMatrix ((c a).lengths₁ (Fin.last N)) (ε₁ a) (k₁ a) *
        (((List.finRange N).flatMap fun j ↦
          [((c a).lengths₁ j.castSucc, true), ((c a).lengths₂ j, false)]).reverse.map
            (fun p ↦ if p.2 then fluxSegmentMatrix p.1 (ε₁ a) (k₁ a)
              else fluxSegmentMatrix p.1 (ε₂ a) (k₂ a))).prod := by
    ext a
    simp [LayeredCell.cellFluxTransferMatrix_def, LayeredCell.layers_def]
  rw [heq]
  exact hlast.mul hprefix

/-- Joint continuity in `(σ, ω)` at `(0, ω₀)` of the unit-cell flux transfer matrix for
`posPerturbedCellA`. -/
theorem continuousAt_posPerturbedCellA_cellFluxTransferMatrix {N : ℕ} (c : LayeredCell N)
    {ε₁ ε₂ k₁ k₂ : ℝ → ℝ} {ω₀ : ℝ}
    (hε₁_cont : ContinuousAt ε₁ ω₀) (hε₂_cont : ContinuousAt ε₂ ω₀)
    (hk₁_cont : ContinuousAt k₁ ω₀) (hk₂_cont : ContinuousAt k₂ ω₀)
    (hε₁_ne : ε₁ ω₀ ≠ 0) (hε₂_ne : ε₂ ω₀ ≠ 0) (hk₁_ne : k₁ ω₀ ≠ 0) (hk₂_ne : k₂ ω₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦
      (posPerturbedCellA c p.1).cellFluxTransferMatrix (ε₁ p.2) (ε₂ p.2) (k₁ p.2) (k₂ p.2))
      (0, ω₀) :=
  continuousAt_cellFluxTransferMatrix
    (fun i ↦ (continuous_posPerturbedCellA_lengths₁ c i).continuousAt.comp continuousAt_fst)
    (fun _ ↦ by simpa using continuousAt_const)
    (hε₁_cont.comp continuousAt_snd) (hε₂_cont.comp continuousAt_snd)
    (hk₁_cont.comp continuousAt_snd) (hk₂_cont.comp continuousAt_snd)
    hε₁_ne hε₂_ne hk₁_ne hk₂_ne

/-- Joint continuity in `(σ, ω)` at `(σ₀, ω₀)` of the reversed unit-cell flux transfer matrix for
`posPerturbedCellA`. -/
theorem continuousAt_posPerturbedCellA_reverse_cellFluxTransferMatrix {N : ℕ} (c : LayeredCell N)
    {ε₁ ε₂ k₁ k₂ : ℝ → ℝ} {σ₀ ω₀ : ℝ}
    (hε₁_cont : ContinuousAt ε₁ ω₀) (hε₂_cont : ContinuousAt ε₂ ω₀)
    (hk₁_cont : ContinuousAt k₁ ω₀) (hk₂_cont : ContinuousAt k₂ ω₀)
    (hε₁_ne : ε₁ ω₀ ≠ 0) (hε₂_ne : ε₂ ω₀ ≠ 0) (hk₁_ne : k₁ ω₀ ≠ 0) (hk₂_ne : k₂ ω₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦
      (posPerturbedCellA c p.1).reverse.cellFluxTransferMatrix
        (ε₁ p.2) (ε₂ p.2) (k₁ p.2) (k₂ p.2))
      (σ₀, ω₀) :=
  continuousAt_cellFluxTransferMatrix
    (fun i ↦ by
      simp only [LayeredCell.reverse_lengths₁]
      exact (continuous_posPerturbedCellA_lengths₁ c i.rev).continuousAt.comp continuousAt_fst)
    (fun _ ↦ by
      simp only [LayeredCell.reverse_lengths₂, posPerturbedCellA_lengths₂]
      exact continuousAt_const)
    (hε₁_cont.comp continuousAt_snd) (hε₂_cont.comp continuousAt_snd)
    (hk₁_cont.comp continuousAt_snd) (hk₂_cont.comp continuousAt_snd)
    hε₁_ne hε₂_ne hk₁_ne hk₂_ne

/-- Joint continuity in `(σ, ω)` at `(0, ω₀)` of the unit-cell flux transfer matrix for
`posPerturbedCellB`. -/
theorem continuousAt_posPerturbedCellB_cellFluxTransferMatrix {N : ℕ} (c : LayeredCell N)
    {ε₁ ε₂ k₁ k₂ : ℝ → ℝ} {ω₀ : ℝ}
    (hε₁_cont : ContinuousAt ε₁ ω₀) (hε₂_cont : ContinuousAt ε₂ ω₀)
    (hk₁_cont : ContinuousAt k₁ ω₀) (hk₂_cont : ContinuousAt k₂ ω₀)
    (hε₁_ne : ε₁ ω₀ ≠ 0) (hε₂_ne : ε₂ ω₀ ≠ 0) (hk₁_ne : k₁ ω₀ ≠ 0) (hk₂_ne : k₂ ω₀ ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ ↦
      (posPerturbedCellB c p.1).cellFluxTransferMatrix (ε₁ p.2) (ε₂ p.2) (k₁ p.2) (k₂ p.2))
      (0, ω₀) :=
  continuousAt_cellFluxTransferMatrix
    (fun i ↦ (continuous_posPerturbedCellB_lengths₁ c i).continuousAt.comp continuousAt_fst)
    (fun _ ↦ by simpa using continuousAt_const)
    (hε₁_cont.comp continuousAt_snd) (hε₂_cont.comp continuousAt_snd)
    (hk₁_cont.comp continuousAt_snd) (hk₂_cont.comp continuousAt_snd)
    hε₁_ne hε₂_ne hk₁_ne hk₂_ne

/-- Continuous convergence of the unit-cell flux transfer matrix for `posPerturbedCellA` as
`σ → 0` at fixed `(ε₁, ε₂, k₁, k₂)`. -/
theorem tendsto_posPerturbedCellA_cellFluxTransferMatrix {N : ℕ} (c : LayeredCell N)
    (ε₁ ε₂ k₁ k₂ : ℝ) :
    Tendsto (fun σ ↦ (posPerturbedCellA c σ).cellFluxTransferMatrix ε₁ ε₂ k₁ k₂)
      (𝓝 0) (𝓝 (c.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂)) := by
  have hcont := continuous_cellFluxTransferMatrix (posPerturbedCellA c)
    (continuous_posPerturbedCellA_lengths₁ c)
    (fun _ ↦ by simp only [posPerturbedCellA_lengths₂]; exact continuous_const) ε₁ ε₂ k₁ k₂
  have ht := hcont.continuousAt (x := 0).tendsto
  rwa [posPerturbedCellA_zero] at ht

/-- Continuous convergence of the unit-cell flux transfer matrix for `posPerturbedCellB` as
`σ → 0` at fixed `(ε₁, ε₂, k₁, k₂)`. -/
theorem tendsto_posPerturbedCellB_cellFluxTransferMatrix {N : ℕ} (c : LayeredCell N)
    (ε₁ ε₂ k₁ k₂ : ℝ) :
    Tendsto (fun σ ↦ (posPerturbedCellB c σ).cellFluxTransferMatrix ε₁ ε₂ k₁ k₂)
      (𝓝 0) (𝓝 (c.cellFluxTransferMatrix ε₁ ε₂ k₁ k₂)) := by
  have hcont := continuous_cellFluxTransferMatrix (posPerturbedCellB c)
    (continuous_posPerturbedCellB_lengths₁ c)
    (fun _ ↦ by simp only [posPerturbedCellB_lengths₂]; exact continuous_const) ε₁ ε₂ k₁ k₂
  have ht := hcont.continuousAt (x := 0).tendsto
  rwa [posPerturbedCellB_zero] at ht

/-- **Lemma 6.3**: under position/symmetry perturbations, if
the perturbed eigenfrequency `ω_pert σ → ω₀` as `σ → 0` and the cell transfer matrices and initial
interface data depend continuously on `(σ, ω)`, then the propagated interface-mode states converge
(`lim_{σ → 0} u_σ = u`) on both half-lines. -/
theorem tendsto_pos_perturbed_mode {α : Type*} {l : Filter α}
    {σ_param ω_pert : α → ℝ} {ω₀ : ℝ}
    {M_right M_left : ℝ → ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {y₀ : ℝ → ℝ → Fin 2 → ℝ}
    (hσ : Tendsto σ_param l (𝓝 0))
    (hω : Tendsto ω_pert l (𝓝 ω₀))
    (hMR_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M_right p.1 p.2 i) (0, ω₀))
    (hML_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M_left p.1 p.2 i) (0, ω₀))
    (hy₀_cont : ContinuousAt (fun p : ℝ × ℝ ↦ y₀ p.1 p.2) (0, ω₀)) :
    (∀ n : ℕ, Tendsto
      (fun a ↦ propagateForward (M_right (σ_param a) (ω_pert a)) (y₀ (σ_param a) (ω_pert a)) n)
      l (𝓝 (propagateForward (M_right 0 ω₀) (y₀ 0 ω₀) n))) ∧
    (∀ n : ℕ, Tendsto
      (fun a ↦ propagateBackward (M_left (σ_param a) (ω_pert a)) (y₀ (σ_param a) (ω_pert a)) n)
      l (𝓝 (propagateBackward (M_left 0 ω₀) (y₀ 0 ω₀) n))) := by
  have hpair : Tendsto (fun a ↦ (σ_param a, ω_pert a)) l (𝓝 (0, ω₀)) := hσ.prodMk_nhds hω
  exact ⟨fun n ↦ tendsto_propagateForward (fun i ↦ (hMR_cont i).tendsto.comp hpair)
    (hy₀_cont.tendsto.comp hpair) n,
    fun n ↦ tendsto_propagateBackward (fun i ↦ (hML_cont i).tendsto.comp hpair)
      (hy₀_cont.tendsto.comp hpair) n⟩

/-- End-to-end **Lemma 6.3**: under position/symmetry
perturbations, if the impedance matching condition `F(σ, ω) := Z̃⁻_σ(ω) + Z̃⁺_σ(ω)` is jointly
continuous with `F(0, ·)` strictly decreasing and vanishing at `ω₀ ∈ (a, b)`, and the perturbed
cell transfer matrices and interface data depend continuously on `(σ, ω)`, then as `σ → 0⁺` the
perturbed eigenfrequency converges (`ω_σ → ω₀`) and the propagated interface-mode states converge
(`lim_{σ → 0⁺} u_σ = u`) on both half-lines. -/
theorem tendsto_pos_perturbed_mode_of_impedance {F : ℝ → ℝ → ℝ} {I : Set ℝ} {a b ω₀ : ℝ}
    {ω_pert : ℝ → ℝ} {M_right M_left : ℝ → ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    {y₀ : ℝ → ℝ → Fin 2 → ℝ}
    (hI : I ∈ 𝓝[≥] (0 : ℝ)) (hF_cont : ContinuousOn (Function.uncurry F) (I ×ˢ Icc a b))
    (hF0_anti : StrictAntiOn (F 0) (Icc a b)) (hω₀_mem : ω₀ ∈ Ioo a b) (hF0_zero : F 0 ω₀ = 0)
    (hω_mem : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ω_pert σ ∈ Icc a b)
    (hF_zero : ∀ᶠ σ in 𝓝[>] (0 : ℝ), F σ (ω_pert σ) = 0)
    (hMR_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M_right p.1 p.2 i) (0, ω₀))
    (hML_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M_left p.1 p.2 i) (0, ω₀))
    (hy₀_cont : ContinuousAt (fun p : ℝ × ℝ ↦ y₀ p.1 p.2) (0, ω₀)) :
    Tendsto ω_pert (𝓝[>] 0) (𝓝 ω₀) ∧
      (∀ n : ℕ, Tendsto
        (fun σ ↦ propagateForward (M_right σ (ω_pert σ)) (y₀ σ (ω_pert σ)) n)
        (𝓝[>] 0) (𝓝 (propagateForward (M_right 0 ω₀) (y₀ 0 ω₀) n))) ∧
      (∀ n : ℕ, Tendsto
        (fun σ ↦ propagateBackward (M_left σ (ω_pert σ)) (y₀ σ (ω_pert σ)) n)
        (𝓝[>] 0) (𝓝 (propagateBackward (M_left 0 ω₀) (y₀ 0 ω₀) n))) := by
  have hω := tendsto_root_of_strictAntiOn_zero hI hF_cont hF0_anti hω₀_mem hF0_zero hω_mem hF_zero
  obtain ⟨hF, hB⟩ := tendsto_pos_perturbed_mode (tendsto_id.mono_left nhdsWithin_le_nhds) hω
    hMR_cont hML_cont hy₀_cont
  exact ⟨hω, hF, hB⟩

/-- Spatial interior segment convergence of flux states under simultaneous length, permittivity, and
wavenumber convergence: `fluxSegmentMatrix (x - a_seg σ) (ε_seg σ) (k_seg σ) *ᵥ y₀ σ` converges
to `fluxSegmentMatrix (x - a₀) ε₀ k₀ *ᵥ y₀_lim` whenever `ε₀ ≠ 0` and `k₀ ≠ 0`. -/
theorem tendsto_pos_perturbed_flux_state {α : Type*} {l : Filter α} (x : ℝ)
    {a_seg ε_seg k_seg : α → ℝ} {y₀ : α → Fin 2 → ℝ} {a₀ ε₀ k₀ : ℝ} {y₀_lim : Fin 2 → ℝ}
    (hε₀ : ε₀ ≠ 0) (hk₀ : k₀ ≠ 0)
    (ha : Tendsto a_seg l (𝓝 a₀)) (hε : Tendsto ε_seg l (𝓝 ε₀)) (hk : Tendsto k_seg l (𝓝 k₀))
    (hy₀ : Tendsto y₀ l (𝓝 y₀_lim)) :
    Tendsto (fun σ ↦ fluxSegmentMatrix (x - a_seg σ) (ε_seg σ) (k_seg σ) *ᵥ y₀ σ) l
      (𝓝 (fluxSegmentMatrix (x - a₀) ε₀ k₀ *ᵥ y₀_lim)) := by
  have hlen : Tendsto (fun σ ↦ x - a_seg σ) l (𝓝 (x - a₀)) := tendsto_const_nhds.sub ha
  have hM : Tendsto (fun σ ↦ fluxSegmentMatrix (x - a_seg σ) (ε_seg σ) (k_seg σ)) l
      (𝓝 (fluxSegmentMatrix (x - a₀) ε₀ k₀)) :=
    (continuousAt_fluxSegmentMatrix_triple hε₀ hk₀).tendsto.comp
      (hlen.prodMk_nhds (hε.prodMk_nhds hk))
  rw [tendsto_pi_nhds] at hy₀ ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i)) 0).mul (hy₀ 0)).add
    (((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i)) 1).mul (hy₀ 1))

/-- Interior segment convergence along `ω_pert σ → ω₀` with moving segment boundary `a_seg σ → a₀`:
if the boundary flux state at `a_seg σ` converges and `u_σ, u_0` satisfy the homogeneous Helmholtz
ODE across `[a_seg σ, x]` and `[a₀, x]`, then `u_σ(x) → u_0(x)` and `u'_σ(x) → u'_0(x)`. -/
theorem tendsto_pos_perturbed_mode_in_segment {x a₀ ω₀ : ℝ} {ω_pert a_seg : ℝ → ℝ}
    {ε_seg k_seg u_pert u'_pert : ℝ → ℝ → ℝ} {u₀ u'₀ : ℝ → ℝ}
    (hω : Tendsto ω_pert (𝓝[>] 0) (𝓝 ω₀))
    (ha : Tendsto a_seg (𝓝[>] 0) (𝓝 a₀))
    (ha₀ : a₀ ≤ x) (ha_le : ∀ᶠ σ in 𝓝[>] (0 : ℝ), a_seg σ ≤ x)
    (hε_cont : ContinuousAt (fun p : ℝ × ℝ ↦ ε_seg p.1 p.2) (0, ω₀))
    (hk_cont : ContinuousAt (fun p : ℝ × ℝ ↦ k_seg p.1 p.2) (0, ω₀))
    (hε₀ : ε_seg 0 ω₀ ≠ 0) (hk₀ : k_seg 0 ω₀ ≠ 0)
    (hode_pert : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ε_seg σ (ω_pert σ) ≠ 0 ∧ k_seg σ (ω_pert σ) ≠ 0 ∧
      ∀ t ∈ Icc (a_seg σ) x, HasDerivAt (u_pert σ) (u'_pert σ t) t ∧
        HasDerivAt (u'_pert σ) (-k_seg σ (ω_pert σ) ^ 2 * u_pert σ t) t)
    (hode₀ : ∀ t ∈ Icc a₀ x, HasDerivAt u₀ (u'₀ t) t ∧ HasDerivAt u'₀ (-k_seg 0 ω₀ ^ 2 * u₀ t) t)
    (hy₀ : Tendsto (fun σ ↦
        ![u_pert σ (a_seg σ), (1 / ε_seg σ (ω_pert σ)) * u'_pert σ (a_seg σ)])
      (𝓝[>] 0) (𝓝 ![u₀ a₀, (1 / ε_seg 0 ω₀) * u'₀ a₀])) :
    Tendsto (fun σ ↦ u_pert σ x) (𝓝[>] 0) (𝓝 (u₀ x)) ∧
      Tendsto (fun σ ↦ u'_pert σ x) (𝓝[>] 0) (𝓝 (u'₀ x)) := by
  have hpair : Tendsto (fun σ : ℝ ↦ (σ, ω_pert σ)) (𝓝[>] 0) (𝓝 (0, ω₀)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hω
  have hε_lim := hε_cont.tendsto.comp hpair
  have hk_lim := hk_cont.tendsto.comp hpair
  have hstate := tendsto_pos_perturbed_flux_state x hε₀ hk₀ ha hε_lim hk_lim hy₀
  have heq_pert : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
      fluxSegmentMatrix (x - a_seg σ) (ε_seg σ (ω_pert σ)) (k_seg σ (ω_pert σ)) *ᵥ
          ![u_pert σ (a_seg σ), (1 / ε_seg σ (ω_pert σ)) * u'_pert σ (a_seg σ)] =
        ![u_pert σ x, (1 / ε_seg σ (ω_pert σ)) * u'_pert σ x] := by
    filter_upwards [ha_le, hode_pert] with σ hle ⟨hεσ, hkσ, hodeσ⟩
    exact fluxSegmentMatrix_mulVec_ode_of_secondOrder hle hεσ hkσ hodeσ
  rw [fluxSegmentMatrix_mulVec_ode_of_secondOrder ha₀ hε₀ hk₀ hode₀] at hstate
  have hflux_lim := hstate.congr' heq_pert
  refine ⟨by simpa using (tendsto_pi_nhds.mp hflux_lim) 0, ?_⟩
  have hflux1_lim : Tendsto (fun σ ↦ (1 / ε_seg σ (ω_pert σ)) * u'_pert σ x)
      (𝓝[>] 0) (𝓝 ((1 / ε_seg 0 ω₀) * u'₀ x)) := by
    simpa using (tendsto_pi_nhds.mp hflux_lim) 1
  have hmul := hε_lim.mul hflux1_lim
  have hlim_eq : ε_seg 0 ω₀ * ((1 / ε_seg 0 ω₀) * u'₀ x) = u'₀ x := by field_simp [hε₀]
  rw [hlim_eq] at hmul
  refine hmul.congr' ?_
  filter_upwards [hode_pert] with σ ⟨hεσ, _, _⟩
  dsimp only [Function.comp_apply]
  field_simp [hεσ]

/-! ### Section 6.2: Drude Permittivity and Five-Particle Unit Cells -/

/-- When `β = 0`, the Drude denominator `1 - 0 * ω ^ 2` is identically `1 ≠ 0`. -/
theorem drudePermittivity_denom_ne_zero_of_beta_zero (ω : ℝ) :
    1 - 0 * ω ^ 2 ≠ 0 := by
  norm_num

/-- For any `β ≥ 0` and any frequency `ω` away from the resonance poles `drudePolePos β` and
`drudePoleNeg β` (`\eqref{def:poles}`), `1 - β * ω ^ 2 ≠ 0`. -/
theorem drudePermittivity_denom_ne_zero {β ω : ℝ} (hβ : 0 ≤ β)
    (hpos : ω ≠ drudePolePos β) (hneg : ω ≠ drudePoleNeg β) :
    1 - β * ω ^ 2 ≠ 0 := by
  rw [drudePolePos_def] at hpos
  rw [drudePoleNeg_def] at hneg
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · exact drudePermittivity_denom_ne_zero_of_beta_zero ω
  · intro hzero
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    have hsq : ω ^ 2 = (Real.sqrt β / β) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hβ]
      field_simp [hβ_ne]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact hpos h
    · exact hneg h

/-- Frequency derivative of `drudePermittivity ε₀ α β` (`\eqref{eq:drude:deriv}`):
`dε/dω(ω) = 2 α β ω / (1 - β ω^2)^2`. -/
theorem hasDerivAt_drudePermittivity {ε₀ α β ω : ℝ} (hden : 1 - β * ω ^ 2 ≠ 0) :
    HasDerivAt (drudePermittivity ε₀ α β) (2 * α * β * ω / (1 - β * ω ^ 2) ^ 2) ω := by
  have hden_deriv : HasDerivAt (fun w : ℝ ↦ 1 - β * w ^ 2) (-2 * β * ω) ω := by
    have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * ω) ω := by
      simpa using hasDerivAt_pow 2 ω
    convert (hasDerivAt_const ω (1 : ℝ)).sub (hpow.const_mul β) using 1
    ring
  have hinv : HasDerivAt (fun w : ℝ ↦ (1 - β * w ^ 2)⁻¹)
      (-(-2 * β * ω) / (1 - β * ω ^ 2) ^ 2) ω :=
    hden_deriv.inv hden
  have hmul : HasDerivAt (fun w : ℝ ↦ ε₀ + α * (1 - β * w ^ 2)⁻¹)
      (α * (-(-2 * β * ω) / (1 - β * ω ^ 2) ^ 2)) ω :=
    (hinv.const_mul α).const_add ε₀
  convert hmul using 1
  · ext w
    simp [drudePermittivity_apply, div_eq_mul_inv]
  · ring

/-- Nonnegativity of `dε/dω` for the Drude permittivity (`\eqref{eq:drude:deriv}`) when `α ≥ 0`,
`β ≥ 0`, and `ω ≥ 0`. -/
theorem deriv_drudePermittivity_nonneg {ε₀ α β ω : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hω : 0 ≤ ω) (hden : 1 - β * ω ^ 2 ≠ 0) :
    0 ≤ deriv (drudePermittivity ε₀ α β) ω := by
  rw [(hasDerivAt_drudePermittivity hden).deriv]
  exact div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα) hβ) hω)
    (sq_nonneg _)

/-- Frequency derivative of the monotonicity-respecting perturbation `f(ω) = -1 / ω^2`
(`\eqref{def:perturbationfunction:resp}`): `df/dω(ω) = 2 / ω^3 > 0` for `ω > 0`. -/
theorem hasDerivAt_pertResp {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (fun w : ℝ ↦ -1 / w ^ 2) (2 / ω ^ 3) ω ∧ 0 < 2 / ω ^ 3 := by
  refine ⟨?_, div_pos zero_lt_two (pow_pos hω 3)⟩
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * ω) ω := by
    simpa using hasDerivAt_pow 2 ω
  have hinv : HasDerivAt (fun w : ℝ ↦ (w ^ 2)⁻¹) (-(2 * ω) / (ω ^ 2) ^ 2) ω :=
    hpow.inv (pow_ne_zero 2 (ne_of_gt hω))
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hfn : (fun w : ℝ ↦ -(w ^ 2)⁻¹) = (fun w : ℝ ↦ -1 / w ^ 2) := by
    ext w
    ring
  rw [← hfn]
  refine hinv.neg.congr_deriv ?_
  field_simp [hω_ne]

/-- Adding `δ * (-1 / ω^2)` (`\eqref{def:perturbationfunction:resp}`) to `drudePermittivity`
preserves `∂_ω ε̃ ≥ 0` for all `δ ≥ 0` and `ω > 0`. -/
theorem deriv_drude_plus_pertResp_nonneg {ε₀ α β δ ω : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hω : 0 < ω) (hden : 1 - β * ω ^ 2 ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ drudePermittivity ε₀ α β w + δ * (-1 / w ^ 2))
      (2 * α * β * ω / (1 - β * ω ^ 2) ^ 2 + δ * (2 / ω ^ 3)) ω ∧
    0 ≤ 2 * α * β * ω / (1 - β * ω ^ 2) ^ 2 + δ * (2 / ω ^ 3) := by
  obtain ⟨hf, hf_pos⟩ := hasDerivAt_pertResp hω
  refine ⟨(hasDerivAt_drudePermittivity hden).add (hf.const_mul δ), ?_⟩
  have h1 : 0 ≤ 2 * α * β * ω / (1 - β * ω ^ 2) ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα) hβ) (le_of_lt hω)) (sq_nonneg _)
  have h2 : 0 ≤ δ * (2 / ω ^ 3) := mul_nonneg hδ (le_of_lt hf_pos)
  linarith

/-- Frequency derivative of the monotonicity-violating perturbation `f(ω) = 1 / ω^2`
(`\eqref{def:perturbationfunction:disresp}`): `df/dω(ω) = -2 / ω^3 < 0` for `ω > 0`. -/
theorem hasDerivAt_pertDisresp {ω : ℝ} (hω : 0 < ω) :
    HasDerivAt (fun w : ℝ ↦ 1 / w ^ 2) (-2 / ω ^ 3) ω ∧ -2 / ω ^ 3 < 0 := by
  refine ⟨?_, div_neg_of_neg_of_pos (by norm_num) (pow_pos hω 3)⟩
  have hpow : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * ω) ω := by
    simpa using hasDerivAt_pow 2 ω
  have hinv : HasDerivAt (fun w : ℝ ↦ (w ^ 2)⁻¹) (-(2 * ω) / (ω ^ 2) ^ 2) ω :=
    hpow.inv (pow_ne_zero 2 (ne_of_gt hω))
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hfn : (fun w : ℝ ↦ (w ^ 2)⁻¹) = (fun w : ℝ ↦ 1 / w ^ 2) := by
    ext w
    ring
  rw [← hfn]
  refine hinv.congr_deriv ?_
  field_simp [hω_ne]

/-- Adding `δ * (1 / ω^2)` (`\eqref{def:perturbationfunction:disresp}`) to `drudePermittivity`
violates `∂_ω ε̃ ≥ 0` for sufficiently large `δ`. -/
theorem deriv_drude_plus_pertDisresp_neg_of_large (ε₀ α β ω : ℝ)
    (hω : 0 < ω) (hden : 1 - β * ω ^ 2 ≠ 0) :
    ∃ δ₀ : ℝ, ∀ δ : ℝ, δ₀ < δ →
      HasDerivAt (fun w : ℝ ↦ drudePermittivity ε₀ α β w + δ * (1 / w ^ 2))
        (2 * α * β * ω / (1 - β * ω ^ 2) ^ 2 + δ * (-2 / ω ^ 3)) ω ∧
      2 * α * β * ω / (1 - β * ω ^ 2) ^ 2 + δ * (-2 / ω ^ 3) < 0 := by
  obtain ⟨hf, _⟩ := hasDerivAt_pertDisresp hω
  refine ⟨(α * β * ω ^ 4) / (1 - β * ω ^ 2) ^ 2, fun δ hδ ↦ ?_⟩
  refine ⟨(hasDerivAt_drudePermittivity hden).add (hf.const_mul δ), ?_⟩
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hω3_pos : 0 < ω ^ 3 := pow_pos hω 3
  have hmul : 2 * α * β * ω / (1 - β * ω ^ 2) ^ 2 < 2 * δ / ω ^ 3 := by
    rw [div_lt_div_iff₀ (sq_pos_of_ne_zero hden) hω3_pos]
    have hδ' : α * β * ω ^ 4 < δ * (1 - β * ω ^ 2) ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_ne_zero hden)).mp hδ
    calc
      2 * α * β * ω * ω ^ 3 = 2 * (α * β * ω ^ 4) := by ring
      _ < 2 * (δ * (1 - β * ω ^ 2) ^ 2) := by linarith
      _ = 2 * δ * (1 - β * ω ^ 2) ^ 2 := by ring
  linarith [show δ * (-2 / ω ^ 3) = -(2 * δ / ω ^ 3) by ring]

/-- The unperturbed five-particle unit cell `fiveParticleCellA θ₁ θ₂ μ` is mirror-symmetric. -/
theorem fiveParticleCellA_isSymmetric (θ₁ θ₂ μ : ℝ) :
    (fiveParticleCellA θ₁ θ₂ μ).IsSymmetric := by
  rw [LayeredCell.isSymmetric_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases j <;> simp

/-- The unperturbed five-particle unit cell `fiveParticleCellB θ₁ θ₂ μ` is mirror-symmetric. -/
theorem fiveParticleCellB_isSymmetric (θ₁ θ₂ μ : ℝ) :
    (fiveParticleCellB θ₁ θ₂ μ).IsSymmetric := by
  rw [LayeredCell.isSymmetric_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases j <;> simp

/-- Total thickness of `fiveParticleCellA θ₁ θ₂ μ` equals `2 θ₁ + 2 θ₂ + 2 μ`. -/
theorem fiveParticleCellA_totalLength (θ₁ θ₂ μ : ℝ) :
    (fiveParticleCellA θ₁ θ₂ μ).totalLength = 2 * θ₁ + 2 * θ₂ + 2 * μ := by
  simp [LayeredCell.totalLength_def, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- Total thickness of `fiveParticleCellB θ₁ θ₂ μ` equals `2 θ₁ + 2 θ₂ + 2 μ`. -/
theorem fiveParticleCellB_totalLength (θ₁ θ₂ μ : ℝ) :
    (fiveParticleCellB θ₁ θ₂ μ).totalLength = 2 * θ₁ + 2 * θ₂ + 2 * μ := by
  simp [LayeredCell.totalLength_def, Fin.sum_univ_three, Fin.sum_univ_two]
  ring

/-- When `θ₁ + θ₂ + μ = 1 / 2`, `fiveParticleCellA θ₁ θ₂ μ` has unit length `1`. -/
theorem fiveParticleCellA_totalLength_eq_one {θ₁ θ₂ μ : ℝ} (h : θ₁ + θ₂ + μ = 1 / 2) :
    (fiveParticleCellA θ₁ θ₂ μ).totalLength = 1 := by
  rw [fiveParticleCellA_totalLength]
  linarith

/-- When `θ₁ + θ₂ + μ = 1 / 2`, `fiveParticleCellB θ₁ θ₂ μ` has unit length `1`. -/
theorem fiveParticleCellB_totalLength_eq_one {θ₁ θ₂ μ : ℝ} (h : θ₁ + θ₂ + μ = 1 / 2) :
    (fiveParticleCellB θ₁ θ₂ μ).totalLength = 1 := by
  rw [fiveParticleCellB_totalLength]
  linarith

/-- Any nonzero position perturbation `σ ≠ 0` breaks the mirror symmetry of `fiveParticleCellA`
while preserving its total cell length. -/
theorem fiveParticleCellA_posPerturbed_not_isSymmetric (θ₁ θ₂ μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ (posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ).IsSymmetric ∧
      (posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ).totalLength = 2 * θ₁ + 2 * θ₂ + 2 * μ := by
  refine ⟨fun hsym ↦ hσ ?_, ?_⟩
  · rw [LayeredCell.isSymmetric_iff] at hsym
    have h0 := hsym.1 0
    simp at h0
    linarith
  · rw [posPerturbedCellA_totalLength (le_refl 2), fiveParticleCellA_totalLength]

/-- Any nonzero position perturbation `σ ≠ 0` breaks the mirror symmetry of `fiveParticleCellB`
while preserving its total cell length. -/
theorem fiveParticleCellB_posPerturbed_not_isSymmetric (θ₁ θ₂ μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ¬ (posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ).IsSymmetric ∧
      (posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ).totalLength = 2 * θ₁ + 2 * θ₂ + 2 * μ := by
  refine ⟨fun hsym ↦ hσ ?_, ?_⟩
  · rw [LayeredCell.isSymmetric_iff] at hsym
    have h0 := hsym.1 0
    simp at h0
    linarith
  · rw [posPerturbedCellB_totalLength (le_refl 2), fiveParticleCellB_totalLength]

/-- Under the five-particle bound `0 ≤ σ ≤ θ₂` (Section 6.2.2, `main.tex:1388`), all layer
thicknesses of both `posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ` and
`posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ` remain nonnegative while total unit-cell length
is preserved. -/
theorem fiveParticleCell_posPerturbed_nonneg_of_le_theta2 {θ₁ θ₂ μ σ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) (hμ : 0 ≤ μ) (hσ₀ : 0 ≤ σ) (hσ : σ ≤ θ₂) :
    (∀ i, 0 ≤ (posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ).lengths₁ i) ∧
      (∀ j, 0 ≤ (posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ).lengths₂ j) ∧
      (∀ i, 0 ≤ (posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ).lengths₁ i) ∧
      (∀ j, 0 ≤ (posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ).lengths₂ j) ∧
      (posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ).totalLength = 2 * θ₁ + 2 * θ₂ + 2 * μ ∧
      (posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ).totalLength = 2 * θ₁ + 2 * θ₂ + 2 * μ := by
  have ha0 : (posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ).lengths₁ 0 = θ₁ := by simp
  have ha1 : (posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ).lengths₁ 1 = 2 * θ₂ - σ := by simp
  have ha2 : (posPerturbedCellA (fiveParticleCellA θ₁ θ₂ μ) σ).lengths₁ 2 = θ₁ + σ := by simp
  have hb0 : (posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ).lengths₁ 0 = θ₂ - σ := by simp
  have hb1 : (posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ).lengths₁ 1 = 2 * θ₁ + σ := by simp
  have hb2 : (posPerturbedCellB (fiveParticleCellB θ₁ θ₂ μ) σ).lengths₁ 2 = θ₂ := by simp
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · fin_cases i
    · simpa [ha0] using hθ₁
    · simpa [ha1] using show 0 ≤ 2 * θ₂ - σ by linarith
    · simpa [ha2] using show 0 ≤ θ₁ + σ by linarith
  · fin_cases j <;> simpa using hμ
  · fin_cases i
    · simpa [hb0] using show 0 ≤ θ₂ - σ by linarith
    · simpa [hb1] using show 0 ≤ 2 * θ₁ + σ by linarith
    · simpa [hb2] using hθ₂
  · fin_cases j <;> simpa using hμ
  · rw [posPerturbedCellA_totalLength (le_refl 2), fiveParticleCellA_totalLength]
  · rw [posPerturbedCellB_totalLength (le_refl 2), fiveParticleCellB_totalLength]

/-! ### Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the five-particle Drude system (`θ₁ = 1/10`, `θ₂ = 3/20`, `μ = 1/4`,
Figure 4) with `drudePermittivity`: unperturbed cells have unit length `1` and mirror symmetry,
`0 ≤ ∂_ω ε_i(ω₀)` away from the poles at `ω₀ = 1`, any `σ ∈ (0, 3/20]` keeps all particle lengths
nonnegative and unit-length `1` while breaking mirror symmetry, and the perturbed cell flux transfer
matrices are jointly continuous at `(σ, ω) = (0, 1)`. -/
theorem nonvacuity_drude_fiveParticle_posPerturbed_cellTransfer :
    let cellA := fiveParticleCellA (1 / 10 : ℝ) (3 / 20) (1 / 4)
    let cellB := fiveParticleCellB (1 / 10 : ℝ) (3 / 20) (1 / 4)
    let ε₁ : ℝ → ℝ := drudePermittivity 1 1 (1 / 4)
    let ε₂ : ℝ → ℝ := drudePermittivity 1 2 (1 / 9)
    let k₁ : ℝ → ℝ := fun ω ↦ ω * Real.sqrt (ε₁ ω)
    let k₂ : ℝ → ℝ := fun ω ↦ ω * Real.sqrt (ε₂ ω)
    cellA.IsSymmetric ∧ cellB.IsSymmetric ∧
      cellA.totalLength = 1 ∧ cellB.totalLength = 1 ∧
      0 ≤ deriv ε₁ 1 ∧ 0 ≤ deriv ε₂ 1 ∧
      (∀ σ ∈ Ioc (0 : ℝ) (3 / 20),
        (∀ i, 0 ≤ (posPerturbedCellA cellA σ).lengths₁ i) ∧
        (∀ i, 0 ≤ (posPerturbedCellB cellB σ).lengths₁ i) ∧
        ¬ (posPerturbedCellA cellA σ).IsSymmetric ∧
        ¬ (posPerturbedCellB cellB σ).IsSymmetric ∧
        (posPerturbedCellA cellA σ).totalLength = 1 ∧
        (posPerturbedCellB cellB σ).totalLength = 1) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦
        (posPerturbedCellA cellA p.1).cellFluxTransferMatrix (ε₁ p.2) (ε₂ p.2) (k₁ p.2) (k₂ p.2))
        (0, 1) ∧
      ContinuousAt (fun p : ℝ × ℝ ↦
        (posPerturbedCellB cellB p.1).cellFluxTransferMatrix (ε₁ p.2) (ε₂ p.2) (k₁ p.2) (k₂ p.2))
        (0, 1) := by
  intro cellA cellB ε₁ ε₂ k₁ k₂
  have hlen_sum : (1 / 10 : ℝ) + 3 / 20 + 1 / 4 = 1 / 2 := by norm_num
  have hlenA : cellA.totalLength = 1 := fiveParticleCellA_totalLength_eq_one hlen_sum
  have hlenB : cellB.totalLength = 1 := fiveParticleCellB_totalLength_eq_one hlen_sum
  have hden1 : 1 - (1 / 4 : ℝ) * (1 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hden2 : 1 - (1 / 9 : ℝ) * (1 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hε₁_pos : 0 < ε₁ 1 := by dsimp [ε₁]; rw [drudePermittivity_def]; norm_num
  have hε₂_pos : 0 < ε₂ 1 := by dsimp [ε₂]; rw [drudePermittivity_def]; norm_num
  have hε₁_cont : ContinuousAt ε₁ 1 := by
    have hfn : ε₁ = fun ω ↦ 1 + 1 / (1 - (1 / 4 : ℝ) * ω ^ 2) :=
      funext (drudePermittivity_def _ _ _)
    rw [hfn]; fun_prop (disch := exact hden1)
  have hε₂_cont : ContinuousAt ε₂ 1 := by
    have hfn : ε₂ = fun ω ↦ 1 + 2 / (1 - (1 / 9 : ℝ) * ω ^ 2) :=
      funext (drudePermittivity_def _ _ _)
    rw [hfn]; fun_prop (disch := exact hden2)
  have hk₁_cont : ContinuousAt k₁ 1 :=
    continuousAt_id.mul (ContinuousAt.comp (Real.continuous_sqrt.continuousAt) hε₁_cont)
  have hk₂_cont : ContinuousAt k₂ 1 :=
    continuousAt_id.mul (ContinuousAt.comp (Real.continuous_sqrt.continuousAt) hε₂_cont)
  have hk₁_ne : k₁ 1 ≠ 0 := mul_ne_zero one_ne_zero (Real.sqrt_pos.mpr hε₁_pos).ne'
  have hk₂_ne : k₂ 1 ≠ 0 := mul_ne_zero one_ne_zero (Real.sqrt_pos.mpr hε₂_pos).ne'
  refine ⟨fiveParticleCellA_isSymmetric _ _ _, fiveParticleCellB_isSymmetric _ _ _, hlenA, hlenB,
    deriv_drudePermittivity_nonneg zero_le_one (by norm_num) zero_le_one hden1,
    deriv_drudePermittivity_nonneg (by norm_num) (by norm_num) zero_le_one hden2,
    fun σ hσ ↦ ?_,
    continuousAt_posPerturbedCellA_cellFluxTransferMatrix cellA hε₁_cont hε₂_cont hk₁_cont hk₂_cont
      hε₁_pos.ne' hε₂_pos.ne' hk₁_ne hk₂_ne,
    continuousAt_posPerturbedCellB_cellFluxTransferMatrix cellB hε₁_cont hε₂_cont hk₁_cont hk₂_cont
      hε₁_pos.ne' hε₂_pos.ne' hk₁_ne hk₂_ne⟩
  have hn := fiveParticleCell_posPerturbed_nonneg_of_le_theta2
    (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num : (0 : ℝ) ≤ 3 / 20)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hσ.1.le hσ.2
  have hnsA := fiveParticleCellA_posPerturbed_not_isSymmetric (1 / 10) (3 / 20) (1 / 4) hσ.1.ne'
  have hnsB := fiveParticleCellB_posPerturbed_not_isSymmetric (1 / 10) (3 / 20) (1 / 4) hσ.1.ne'
  exact ⟨hn.1, hn.2.2.1, hnsA.1, hnsB.1, by linarith [hn.2.2.2.2.1], by linarith [hn.2.2.2.2.2]⟩

/-- Non-vacuity witness for `tendsto_pos_perturbed_mode_of_impedance` using position-perturbed
five-particle unit cells `posPerturbedCellA` (spatially reversed for backward propagation) and
`posPerturbedCellB`, dispersive permittivity, and matching condition
`F(σ, w) = √((w + 1)^2 + σ) / w^2 - 2 w` vanishing at `ω₀ = 1`. -/
theorem nonvacuity_tendsto_pos_perturbed_mode_of_impedance :
    let cellA := fiveParticleCellA (1 / 10 : ℝ) (3 / 20) (1 / 4)
    let cellB := fiveParticleCellB (1 / 10 : ℝ) (3 / 20) (1 / 4)
    let ε₁ : ℝ → ℝ := drudePermittivity 1 1 (1 / 4)
    let ε₂ : ℝ → ℝ := drudePermittivity 1 2 (1 / 9)
    let k₁ : ℝ → ℝ := fun ω ↦ ω * Real.sqrt (ε₁ ω)
    let k₂ : ℝ → ℝ := fun ω ↦ ω * Real.sqrt (ε₂ ω)
    let M_right : ℝ → ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun σ ω _ ↦
      (posPerturbedCellB cellB σ).cellFluxTransferMatrix (ε₁ ω) (ε₂ ω) (k₁ ω) (k₂ ω)
    let M_left : ℝ → ℝ → ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun σ ω _ ↦
      (posPerturbedCellA cellA σ).reverse.cellFluxTransferMatrix (ε₁ ω) (ε₂ ω) (k₁ ω) (k₂ ω)
    let y₀ : ℝ → ℝ → Fin 2 → ℝ := fun σ ω ↦ ![1, -ω - σ]
    let F : ℝ → ℝ → ℝ := fun σ w ↦ -2 * w + Real.sqrt ((w + 1) ^ 2 + σ) / w ^ 2
    ∃ ω_pert : ℝ → ℝ,
      (∀ᶠ σ in 𝓝[>] (0 : ℝ), ω_pert σ ∈ Icc (1 / 2 : ℝ) 2 ∧ F σ (ω_pert σ) = 0) ∧
      Tendsto ω_pert (𝓝[>] 0) (𝓝 1) ∧
      (∀ n : ℕ, Tendsto
        (fun σ ↦ propagateForward (M_right σ (ω_pert σ)) (y₀ σ (ω_pert σ)) n)
        (𝓝[>] 0) (𝓝 (propagateForward (M_right 0 1) (y₀ 0 1) n))) ∧
      (∀ n : ℕ, Tendsto
        (fun σ ↦ propagateBackward (M_left σ (ω_pert σ)) (y₀ σ (ω_pert σ)) n)
        (𝓝[>] 0) (𝓝 (propagateBackward (M_left 0 1) (y₀ 0 1) n))) ∧
      (∀ σ : ℝ,
        (reflectionMatrix * M_left σ 1 0 * reflectionMatrix) *
          (posPerturbedCellA cellA σ).cellFluxTransferMatrix (ε₁ 1) (ε₂ 1) (k₁ 1) (k₂ 1) = 1) ∧
      M_left 0 1 0 = cellA.cellFluxTransferMatrix (ε₁ 1) (ε₂ 1) (k₁ 1) (k₂ 1) := by
  intro cellA cellB ε₁ ε₂ k₁ k₂ M_right M_left y₀ F
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE zero_lt_one
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc (1 / 2) 2) :=
    fun ⟨d, w⟩ ⟨_, hw⟩ ↦ ContinuousAt.continuousWithinAt
      (show ContinuousAt (fun p : ℝ × ℝ ↦
        -2 * p.2 + Real.sqrt ((p.2 + 1) ^ 2 + p.1) / p.2 ^ 2) (d, w) by
        fun_prop (disch := exact pow_ne_zero 2 (by linarith [hw.1])))
  have hF0_anti : StrictAntiOn (F 0) (Icc (1 / 2) 2) := fun w₁ hw₁ w₂ hw₂ hlt ↦ by
    have h1 : 0 < w₁ := by linarith [hw₁.1]
    have h2 : 0 < w₂ := by linarith [hw₂.1]
    have hZ : ∀ w : ℝ, 0 < w →
        Real.sqrt ((w + 1) ^ 2 + 0) / w ^ 2 = 1 / w + 1 / w ^ 2 := fun w hw ↦ by
      rw [add_zero, Real.sqrt_sq (by linarith)]; field_simp [ne_of_gt hw]
    dsimp [F]; rw [hZ w₁ h1, hZ w₂ h2]
    have hi1 := one_div_lt_one_div_of_lt h1 hlt
    have hi2 := one_div_lt_one_div_of_lt (sq_pos_of_pos h1) (sq_lt_sq' (by linarith) hlt)
    linarith
  have hF0_zero : F 0 1 = 0 := by
    dsimp [F]
    rw [show ((1 : ℝ) + 1) ^ 2 + 0 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hex_root : ∀ σ ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (1 / 2 : ℝ) 2, F σ w = 0 := fun σ hσ ↦ by
    have hleft : 0 ≤ F σ (1 / 2) := by
      dsimp [F]
      have hsq : (3 / 2 : ℝ) ≤ Real.sqrt ((1 / 2 + 1) ^ 2 + σ) :=
        Real.le_sqrt_of_sq_le (by linarith [hσ.1])
      have hdiv : (3 / 2 : ℝ) / (1 / 2 : ℝ) ^ 2 ≤ Real.sqrt ((1 / 2 + 1) ^ 2 + σ) / (1 / 2) ^ 2 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      linarith
    have hright : F σ 2 ≤ 0 := by
      dsimp [F]
      have hsq : Real.sqrt ((2 + 1 : ℝ) ^ 2 + σ) ≤ 4 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [hσ.2]⟩
      have hdiv : Real.sqrt ((2 + 1 : ℝ) ^ 2 + σ) / 2 ^ 2 ≤ 4 / 2 ^ 2 :=
        div_le_div_of_nonneg_right hsq (by norm_num)
      linarith
    have hcontσ : ContinuousOn (F σ) (Icc (1 / 2) 2) :=
      hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨hσ, hx⟩
    exact intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 2) hcontσ ⟨hright, hleft⟩
  classical
  let ω_pert : ℝ → ℝ := fun σ ↦
    if h : σ ∈ Icc (0 : ℝ) 1 then (hex_root σ h).choose else 1
  have hω_mem : ∀ᶠ σ in 𝓝[>] (0 : ℝ), ω_pert σ ∈ Icc (1 / 2 : ℝ) 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
    have hmem := Ioo_subset_Icc_self hσ
    dsimp [ω_pert]; rw [dite_eq_left hmem]; exact (hex_root σ hmem).choose_spec.1
  have hF_zero : ∀ᶠ σ in 𝓝[>] (0 : ℝ), F σ (ω_pert σ) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with σ hσ
    have hmem := Ioo_subset_Icc_self hσ
    dsimp [ω_pert]; rw [dite_eq_left hmem]; exact (hex_root σ hmem).choose_spec.2
  have hden1 : 1 - (1 / 4 : ℝ) * (1 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hden2 : 1 - (1 / 9 : ℝ) * (1 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hε₁_pos : 0 < ε₁ 1 := by dsimp [ε₁]; rw [drudePermittivity_def]; norm_num
  have hε₂_pos : 0 < ε₂ 1 := by dsimp [ε₂]; rw [drudePermittivity_def]; norm_num
  have hε₁_cont : ContinuousAt ε₁ 1 := by
    have hfn : ε₁ = fun ω ↦ 1 + 1 / (1 - (1 / 4 : ℝ) * ω ^ 2) :=
      funext (drudePermittivity_def _ _ _)
    rw [hfn]; fun_prop (disch := exact hden1)
  have hε₂_cont : ContinuousAt ε₂ 1 := by
    have hfn : ε₂ = fun ω ↦ 1 + 2 / (1 - (1 / 9 : ℝ) * ω ^ 2) :=
      funext (drudePermittivity_def _ _ _)
    rw [hfn]; fun_prop (disch := exact hden2)
  have hk₁_cont : ContinuousAt k₁ 1 :=
    continuousAt_id.mul (ContinuousAt.comp (Real.continuous_sqrt.continuousAt) hε₁_cont)
  have hk₂_cont : ContinuousAt k₂ 1 :=
    continuousAt_id.mul (ContinuousAt.comp (Real.continuous_sqrt.continuousAt) hε₂_cont)
  have hk₁_ne : k₁ 1 ≠ 0 := mul_ne_zero one_ne_zero (Real.sqrt_pos.mpr hε₁_pos).ne'
  have hk₂_ne : k₂ 1 ≠ 0 := mul_ne_zero one_ne_zero (Real.sqrt_pos.mpr hε₂_pos).ne'
  have hMR_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M_right p.1 p.2 i) (0, 1) := fun _ ↦
    continuousAt_posPerturbedCellB_cellFluxTransferMatrix cellB hε₁_cont hε₂_cont hk₁_cont hk₂_cont
      hε₁_pos.ne' hε₂_pos.ne' hk₁_ne hk₂_ne
  have hML_cont : ∀ i : ℕ, ContinuousAt (fun p : ℝ × ℝ ↦ M_left p.1 p.2 i) (0, 1) := fun _ ↦
    continuousAt_posPerturbedCellA_reverse_cellFluxTransferMatrix cellA hε₁_cont hε₂_cont hk₁_cont
      hk₂_cont hε₁_pos.ne' hε₂_pos.ne' hk₁_ne hk₂_ne
  have hy₀_cont : ContinuousAt (fun p : ℝ × ℝ ↦ y₀ p.1 p.2) (0, 1) := by
    rw [continuousAt_pi]; intro i
    fin_cases i
    · dsimp [y₀]; exact continuousAt_const
    · dsimp [y₀]; fun_prop
  obtain ⟨hω, hFwd, hBwd⟩ := tendsto_pos_perturbed_mode_of_impedance hI hF_cont hF0_anti
    ⟨by norm_num, by norm_num⟩ hF0_zero hω_mem hF_zero hMR_cont hML_cont hy₀_cont
  have hinv : ∀ σ : ℝ,
      (reflectionMatrix * M_left σ 1 0 * reflectionMatrix) *
        (posPerturbedCellA cellA σ).cellFluxTransferMatrix (ε₁ 1) (ε₂ 1) (k₁ 1) (k₂ 1) = 1 :=
    fun σ ↦
      (reflectionMatrix_conj_cellFluxTransferMatrix_reverse (posPerturbedCellA cellA σ)
        hε₁_pos.ne' hε₂_pos.ne' hk₁_ne hk₂_ne).1
  have hM0 : M_left 0 1 0 = cellA.cellFluxTransferMatrix (ε₁ 1) (ε₂ 1) (k₁ 1) (k₂ 1) := by
    dsimp only [M_left]
    rw [posPerturbedCellA_zero,
      cellA.reverse_eq_self_of_isSymmetric (fiveParticleCellA_isSymmetric _ _ _)]
  exact ⟨ω_pert, hω_mem.and hF_zero, hω, hFwd, hBwd, hinv, hM0⟩

end Papers.arxiv_2311_05998
