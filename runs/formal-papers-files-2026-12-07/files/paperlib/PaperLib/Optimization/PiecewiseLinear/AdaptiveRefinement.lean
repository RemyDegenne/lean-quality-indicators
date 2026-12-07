module

public import PaperLib.Optimization.PiecewiseLinear.ConvexCombination

/-!
# Adaptive Piecewise-Linear Grid Refinement and Finite Termination

Reusable optimization infrastructure for adaptive piecewise-linear (PWL) grid refinement over
finite interval subdivisions `IntervalSubdivision a b`: equidistant single-cell subdivision
`subdivideCell`, constructive cell-count potential `refinableCellCount`, uniform-continuity
cell-length error thresholds, finite termination of adaptive MILP refinement chains, and MILP output
optimality and approximation guarantees.

## Main declarations

- **Equidistant cell subdivision**: `Optimization.subdivideCell`, `Optimization.subdivideCell_def`,
  `Optimization.subdivideCell_n`, `Optimization.subdivideCell_pts_left`,
  `Optimization.subdivideCell_pts_mid`, `Optimization.subdivideCell_pts_right`,
  `Optimization.subdivideCell_cell_len_left`, `Optimization.subdivideCell_cell_len_mid`,
  `Optimization.subdivideCell_cell_len_right`, `Optimization.subdivideCell_strictMono`,
  `Optimization.subdivideCell_node_subset`, `Optimization.range_pts_subset_subdivideCell`.
- **Constructive cell-count potential**: `Optimization.refinableCellCount`,
  `Optimization.refinableCellCount_def`, `Optimization.refinableCellCount_antitone`,
  `Optimization.refinableCellCount_nonpos`, `Optimization.refinableCellCount_zero`,
  `Optimization.refinableCellCount_mul_le`, `Optimization.refinableCellCount_le_floor`,
  `Optimization.refinableCellCount_subdivideCell_eq`.
- **Uniform-continuity error thresholds**:
  `Optimization.exists_cell_len_bound_of_continuousOn`,
  `Optimization.exists_fin_cell_len_bound_of_continuousOn`,
  `Optimization.cell_len_ge_of_satisfiesPwlEnvelopeMILP_gt`.
- **Adaptive MILP refinement & termination**: `Optimization.IsAdaptiveRefinementStep`,
  `Optimization.isAdaptiveRefinementStep_def`, `Optimization.isAdaptiveRefinementStep_iff`,
  `Optimization.adaptiveRefinement_step_bound_of_modulus`,
  `Optimization.adaptiveRefinement_step_bound`, `Optimization.not_infinite_adaptiveRefinement`,
  `Optimization.forall_abs_sub_le_of_not_isAdaptiveRefinementStep`,
  `Optimization.IsOptimalAdaptiveRefinementStep`,
  `Optimization.isOptimalAdaptiveRefinementStep_def`,
  `Optimization.isOptimalAdaptiveRefinementStep_iff`,
  `Optimization.IsOptimalAdaptiveRefinementStep.to_isAdaptiveRefinementStep`,
  `Optimization.optimalAdaptiveRefinement_step_bound`,
  `Optimization.not_infinite_optimalAdaptiveRefinement`,
  `Optimization.adaptiveRefinement_ensure_bounds`,
  `Optimization.exists_terminating_optimalAdaptiveRefinement`.
- **Sharpness**: `Optimization.not_terminates_at_zero_tol`.
-/

public section

namespace Optimization

/-! ### Equidistant single-cell subdivision -/

section SubdivideCell

/-- Equidistant single-cell subdivision of `P : IntervalSubdivision a b` at cell `k₀` into `L + 1`
equal subcells (`0 < L`), inserting `L` interior points inside `[P.pts k₀.castSucc, P.pts k₀.succ]`.
-/
@[expose]
noncomputable def subdivideCell {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    (L : ℕ) (_hL : 0 < L) : IntervalSubdivision a b where
  n := P.n + L
  hn := Nat.add_pos_left P.hn L
  pts j :=
    if h1 : j.val ≤ k₀.val then P.pts ⟨j.val, by omega⟩
    else if h2 : j.val ≤ k₀.val + L then
      P.pts k₀.castSucc + ((j.val - k₀.val : ℕ) : ℝ) *
        ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1))
    else P.pts ⟨j.val - L, by omega⟩
  monotone := by
    refine Fin.monotone_iff_le_succ.mpr fun j ↦ sub_nonneg.mp ?_
    have hstep : 0 ≤ (P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1) :=
      div_nonneg (P.sub_nonneg_pts k₀) (by positivity)
    simp only [Fin.val_castSucc, Fin.val_succ]
    rcases lt_or_ge j.val k₀.val with hlt | hge
    · have h1 : j.val ≤ k₀.val := hlt.le
      have h2 : j.val + 1 ≤ k₀.val := hlt
      simp only [h1, h2, ↓reduceDIte]
      have hsucc : (⟨j.val + 1, by omega⟩ : Fin (P.n + 1)) =
          (⟨j.val, hlt.trans k₀.isLt⟩ : Fin P.n).succ := Fin.ext rfl
      have hcast : (⟨j.val, by omega⟩ : Fin (P.n + 1)) =
          (⟨j.val, hlt.trans k₀.isLt⟩ : Fin P.n).castSucc := Fin.ext rfl
      rw [hsucc, hcast]; exact P.sub_nonneg_pts _
    · rcases le_or_gt j.val (k₀.val + L) with hle | hgt
      · have hleft : (if h1 : j.val ≤ k₀.val then P.pts ⟨j.val, by omega⟩
            else if h2 : j.val ≤ k₀.val + L then P.pts k₀.castSucc + ((j.val - k₀.val : ℕ) : ℝ) *
              ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1))
            else P.pts ⟨j.val - L, by omega⟩) = P.pts k₀.castSucc + ((j.val - k₀.val : ℕ) : ℝ) *
              ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1)) := by
          by_cases heq : j.val = k₀.val
          · have h1 : j.val ≤ k₀.val := heq.le
            simp only [h1, ↓reduceDIte]
            simp only [heq, tsub_self, Nat.cast_zero, zero_mul, add_zero]
            exact congrArg P.pts (Fin.ext rfl)
          · simp only [show ¬ j.val ≤ k₀.val by omega, ↓reduceDIte, hle]
        have hright : (if h1 : j.val + 1 ≤ k₀.val then P.pts ⟨j.val + 1, by omega⟩
            else if h2 : j.val + 1 ≤ k₀.val + L then
              P.pts k₀.castSucc + ((j.val + 1 - k₀.val : ℕ) : ℝ) *
                ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1))
            else P.pts ⟨j.val + 1 - L, by omega⟩) =
            P.pts k₀.castSucc + (((j.val - k₀.val : ℕ) : ℝ) + 1) *
              ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1)) := by
          by_cases hlt' : j.val < k₀.val + L
          · simp only [show ¬ j.val + 1 ≤ k₀.val by omega, ↓reduceDIte,
              show j.val + 1 ≤ k₀.val + L by omega]
            rw [show j.val + 1 - k₀.val = (j.val - k₀.val) + 1 by omega, Nat.cast_add, Nat.cast_one]
          · have hlast : j.val = k₀.val + L := by omega
            have h1 : ¬ j.val + 1 ≤ k₀.val := by omega
            have h2 : ¬ j.val + 1 ≤ k₀.val + L := by omega
            simp only [h1, h2, ↓reduceDIte]
            have hidx : (⟨j.val + 1 - L, by omega⟩ : Fin (P.n + 1)) = k₀.succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
            rw [hidx, hlast, Nat.add_sub_cancel_left, mul_div_cancel₀ _ hL1, add_sub_cancel]
        rw [hleft, hright]; linarith
      · simp only [show ¬ j.val ≤ k₀.val by omega, show ¬ j.val ≤ k₀.val + L by omega,
          show ¬ j.val + 1 ≤ k₀.val by omega, show ¬ j.val + 1 ≤ k₀.val + L by omega, ↓reduceDIte]
        have hsucc : (⟨j.val + 1 - L, by omega⟩ : Fin (P.n + 1)) =
            (⟨j.val - L, by omega⟩ : Fin P.n).succ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have hcast : (⟨j.val - L, by omega⟩ : Fin (P.n + 1)) =
            (⟨j.val - L, by omega⟩ : Fin P.n).castSucc := Fin.ext rfl
        rw [hsucc, hcast]; exact P.sub_nonneg_pts _
  pts_zero := by
    have h0 : (0 : Fin (P.n + L + 1)).val ≤ k₀.val := Nat.zero_le _
    simp only [h0, ↓reduceDIte]; exact P.pts_zero
  pts_last := by
    have h1 : ¬ (Fin.last (P.n + L)).val ≤ k₀.val := by rw [Fin.val_last]; omega
    have h2 : ¬ (Fin.last (P.n + L)).val ≤ k₀.val + L := by rw [Fin.val_last]; omega
    simp only [h1, ↓reduceDIte, h2]
    have hlast : (⟨(Fin.last (P.n + L)).val - L, by omega⟩ : Fin (P.n + 1)) = Fin.last P.n :=
      Fin.ext (by simp)
    rw [hlast, P.pts_last]

/-- Definitional unfolding of `(subdivideCell P k₀ L hL).pts`. -/
theorem subdivideCell_def {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    (L : ℕ) (hL : 0 < L) (j : Fin (P.n + L + 1)) :
    (subdivideCell P k₀ L hL).pts j =
      if h1 : j.val ≤ k₀.val then P.pts ⟨j.val, by omega⟩
      else if h2 : j.val ≤ k₀.val + L then
        P.pts k₀.castSucc + ((j.val - k₀.val : ℕ) : ℝ) *
          ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1))
      else P.pts ⟨j.val - L, by omega⟩ := rfl

/-- Cell count of `subdivideCell P k₀ L hL`. -/
@[simp, grind =]
theorem subdivideCell_n {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    (L : ℕ) (hL : 0 < L) : (subdivideCell P k₀ L hL).n = P.n + L := rfl

/-- Left nodes (`j ≤ k₀`) are preserved by `subdivideCell`. -/
theorem subdivideCell_pts_left {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    {L : ℕ} (hL : 0 < L) {j : Fin (P.n + L + 1)} (hj : j.val ≤ k₀.val) :
    (subdivideCell P k₀ L hL).pts j = P.pts ⟨j.val, by omega⟩ := by
  rw [subdivideCell_def]; simp only [hj, ↓reduceDIte]

/-- Interior nodes (`k₀ < j ≤ k₀ + L`) inserted by `subdivideCell` are equidistant across cell
`k₀`. -/
theorem subdivideCell_pts_mid {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    {L : ℕ} (hL : 0 < L) {j : Fin (P.n + L + 1)} (hj1 : k₀.val < j.val)
    (hj2 : j.val ≤ k₀.val + L) :
    (subdivideCell P k₀ L hL).pts j = P.pts k₀.castSucc + ((j.val - k₀.val : ℕ) : ℝ) *
      ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1)) := by
  rw [subdivideCell_def]; simp only [not_le.mpr hj1, ↓reduceDIte, hj2]

/-- Right nodes (`k₀ + L < j`) shift index by `L` and preserve `P.pts`. -/
theorem subdivideCell_pts_right {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    {L : ℕ} (hL : 0 < L) {j : Fin (P.n + L + 1)} (hj : k₀.val + L < j.val) :
    (subdivideCell P k₀ L hL).pts j = P.pts ⟨j.val - L, by omega⟩ := by
  have h1 : ¬ j.val ≤ k₀.val := by omega
  have h2 : ¬ j.val ≤ k₀.val + L := not_le.mpr hj
  rw [subdivideCell_def]; simp only [h1, ↓reduceDIte, h2]

/-- Left cells (`k < k₀`) keep their original lengths under `subdivideCell`. -/
theorem subdivideCell_cell_len_left {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    {L : ℕ} (hL : 0 < L) {k : Fin (P.n + L)} (hk : k.val < k₀.val) :
    (subdivideCell P k₀ L hL).pts k.succ - (subdivideCell P k₀ L hL).pts k.castSucc =
      P.pts (⟨k.val, hk.trans k₀.isLt⟩ : Fin P.n).succ -
        P.pts (⟨k.val, hk.trans k₀.isLt⟩ : Fin P.n).castSucc := by
  rw [subdivideCell_pts_left P k₀ hL (by rw [Fin.val_succ]; omega),
    subdivideCell_pts_left P k₀ hL (by rw [Fin.val_castSucc]; exact hk.le)]
  rfl

/-- Each of the `L + 1` subcells `k₀, ..., k₀ + L` produced by `subdivideCell` has length
`(P.pts k₀.succ - P.pts k₀.castSucc) / (L + 1 : ℝ)`. -/
theorem subdivideCell_cell_len_mid {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    {L : ℕ} (hL : 0 < L) {k : Fin (P.n + L)} (hk1 : k₀.val ≤ k.val)
    (hk2 : k.val ≤ k₀.val + L) :
    (subdivideCell P k₀ L hL).pts k.succ - (subdivideCell P k₀ L hL).pts k.castSucc =
      (P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1) := by
  have hleft : (subdivideCell P k₀ L hL).pts k.castSucc = P.pts k₀.castSucc +
      ((k.val - k₀.val : ℕ) : ℝ) * ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1)) := by
    by_cases heq : k.val = k₀.val
    · rw [subdivideCell_pts_left P k₀ hL (by rw [Fin.val_castSucc]; omega)]
      have hidx : (⟨k.castSucc.val, by rw [Fin.val_castSucc]; omega⟩ : Fin (P.n + 1)) =
          k₀.castSucc := Fin.ext (by simp [heq])
      rw [hidx, heq]; simp
    · exact subdivideCell_pts_mid P k₀ hL (by rw [Fin.val_castSucc]; omega)
        (by rw [Fin.val_castSucc]; exact hk2)
  have hright : (subdivideCell P k₀ L hL).pts k.succ = P.pts k₀.castSucc +
      (((k.val - k₀.val : ℕ) : ℝ) + 1) *
        ((P.pts k₀.succ - P.pts k₀.castSucc) / ((L : ℝ) + 1)) := by
    by_cases hlt : k.val < k₀.val + L
    · rw [subdivideCell_pts_mid P k₀ hL (by rw [Fin.val_succ]; omega)
        (by rw [Fin.val_succ]; omega), Fin.val_succ]
      rw [show k.val + 1 - k₀.val = (k.val - k₀.val) + 1 by omega, Nat.cast_add, Nat.cast_one]
    · have hlast : k.val = k₀.val + L := by omega
      rw [subdivideCell_pts_right P k₀ hL (by rw [Fin.val_succ]; omega)]
      have hidx : (⟨k.succ.val - L, by rw [Fin.val_succ]; omega⟩ : Fin (P.n + 1)) = k₀.succ :=
        Fin.ext (by simp only [Fin.val_succ, hlast]; omega)
      have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
      rw [hidx, hlast, Nat.add_sub_cancel_left, mul_div_cancel₀ _ hL1, add_sub_cancel]
  rw [hleft, hright]; ring

/-- Right cells (`k₀ + L < k`) keep their original shifted lengths under `subdivideCell`. -/
theorem subdivideCell_cell_len_right {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    {L : ℕ} (hL : 0 < L) {k : Fin (P.n + L)} (hk : k₀.val + L < k.val) :
    (subdivideCell P k₀ L hL).pts k.succ - (subdivideCell P k₀ L hL).pts k.castSucc =
      P.pts (⟨k.val - L, by omega⟩ : Fin P.n).succ -
        P.pts (⟨k.val - L, by omega⟩ : Fin P.n).castSucc := by
  rw [subdivideCell_pts_right P k₀ hL (by rw [Fin.val_succ]; omega),
    subdivideCell_pts_right P k₀ hL (by rw [Fin.val_castSucc]; exact hk)]
  congr 1; exact congrArg P.pts (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- `subdivideCell` preserves strict monotonicity of breakpoints. -/
theorem subdivideCell_strictMono {a b : ℝ} {P : IntervalSubdivision a b}
    (hstrict : StrictMono P.pts) (k₀ : Fin P.n) (L : ℕ) (hL : 0 < L) :
    StrictMono (subdivideCell P k₀ L hL).pts := by
  refine Fin.strictMono_iff_lt_succ.mpr fun j ↦ sub_pos.mp ?_
  have hj_lt : j.val < P.n + L := j.isLt
  rcases lt_or_ge j.val k₀.val with hlt | hge
  · have hlen := subdivideCell_cell_len_left P k₀ hL (k := ⟨j.val, hj_lt⟩) hlt
    change 0 < (subdivideCell P k₀ L hL).pts (⟨j.val, hj_lt⟩ : Fin (P.n + L)).succ -
      (subdivideCell P k₀ L hL).pts (⟨j.val, hj_lt⟩ : Fin (P.n + L)).castSucc
    rw [hlen]; exact sub_pos.mpr (hstrict (Fin.castSucc_lt_succ (i := ⟨j.val, hlt.trans k₀.isLt⟩)))
  · rcases le_or_gt j.val (k₀.val + L) with hle | hgt
    · have hlen := subdivideCell_cell_len_mid P k₀ hL (k := ⟨j.val, hj_lt⟩) hge hle
      change 0 < (subdivideCell P k₀ L hL).pts (⟨j.val, hj_lt⟩ : Fin (P.n + L)).succ -
        (subdivideCell P k₀ L hL).pts (⟨j.val, hj_lt⟩ : Fin (P.n + L)).castSucc
      rw [hlen]; exact div_pos (sub_pos.mpr (hstrict k₀.castSucc_lt_succ)) (by positivity)
    · have hlen := subdivideCell_cell_len_right P k₀ hL (k := ⟨j.val, hj_lt⟩) hgt
      change 0 < (subdivideCell P k₀ L hL).pts (⟨j.val, hj_lt⟩ : Fin (P.n + L)).succ -
        (subdivideCell P k₀ L hL).pts (⟨j.val, hj_lt⟩ : Fin (P.n + L)).castSucc
      rw [hlen]; exact sub_pos.mpr (hstrict (Fin.castSucc_lt_succ (i := ⟨j.val - L, by omega⟩)))

/-- Every node `P.pts i` of `P` remains a node of `subdivideCell P k₀ L hL`. -/
theorem subdivideCell_node_subset {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    (L : ℕ) (hL : 0 < L) (i : Fin (P.n + 1)) :
    ∃ j : Fin (P.n + L + 1), (subdivideCell P k₀ L hL).pts j = P.pts i := by
  by_cases hi : i.val ≤ k₀.val
  · refine ⟨⟨i.val, by omega⟩, ?_⟩; rw [subdivideCell_pts_left P k₀ hL hi]
  · refine ⟨⟨i.val + L, by omega⟩, ?_⟩
    rw [subdivideCell_pts_right P k₀ hL (by simp only; omega)]
    exact congrArg P.pts (Fin.ext (by simp))

/-- Set-range version of `subdivideCell_node_subset`. -/
theorem range_pts_subset_subdivideCell {a b : ℝ} (P : IntervalSubdivision a b) (k₀ : Fin P.n)
    (L : ℕ) (hL : 0 < L) : Set.range P.pts ⊆ Set.range (subdivideCell P k₀ L hL).pts := by
  rintro x ⟨i, rfl⟩; exact subdivideCell_node_subset P k₀ L hL i

end SubdivideCell

/-! ### Constructive cell-count potential -/

section RefinableCellCount

/-- Constructive cell-count potential: number of cells of `P : IntervalSubdivision a b` with length
at least `δ`. -/
@[expose]
noncomputable def refinableCellCount {a b : ℝ} (δ : ℝ) (P : IntervalSubdivision a b) : ℕ :=
  (@Finset.filter (Fin P.n) (fun k ↦ δ ≤ P.pts k.succ - P.pts k.castSucc)
    (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding lemma for `refinableCellCount`. -/
theorem refinableCellCount_def {a b : ℝ} (δ : ℝ) (P : IntervalSubdivision a b) :
    refinableCellCount δ P =
      (@Finset.filter (Fin P.n) (fun k ↦ δ ≤ P.pts k.succ - P.pts k.castSucc)
        (Classical.decPred _) Finset.univ).card := rfl

/-- Antitonicity of `refinableCellCount` in the cell-length threshold `δ`. -/
theorem refinableCellCount_antitone {a b : ℝ} (P : IntervalSubdivision a b) {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) : refinableCellCount δ₂ P ≤ refinableCellCount δ₁ P := by
  classical
  refine Finset.card_le_card fun k hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  exact hδ.trans hk

/-- When `δ ≤ 0`, every cell has nonnegative length `≥ δ`, so `refinableCellCount δ P = P.n`. -/
theorem refinableCellCount_nonpos {a b : ℝ} (P : IntervalSubdivision a b) {δ : ℝ} (hδ : δ ≤ 0) :
    refinableCellCount δ P = P.n := by
  classical
  have hfilt : @Finset.filter (Fin P.n) (fun k ↦ δ ≤ P.pts k.succ - P.pts k.castSucc)
      (Classical.decPred _) Finset.univ = Finset.univ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hδ.trans (P.sub_nonneg_pts k)
  rw [refinableCellCount_def, hfilt, Finset.card_univ, Fintype.card_fin]

/-- At threshold `0`, every cell has nonnegative length, so `refinableCellCount 0 P = P.n`. -/
@[simp, grind =]
theorem refinableCellCount_zero {a b : ℝ} (P : IntervalSubdivision a b) :
    refinableCellCount 0 P = P.n :=
  refinableCellCount_nonpos P le_rfl

/-- Total-length bound: `(refinableCellCount δ P : ℝ) * δ ≤ b - a`. -/
theorem refinableCellCount_mul_le {a b : ℝ} (δ : ℝ) (P : IntervalSubdivision a b) :
    (refinableCellCount δ P : ℝ) * δ ≤ b - a := by
  classical
  let S := @Finset.filter (Fin P.n) (fun k ↦ δ ≤ P.pts k.succ - P.pts k.castSucc)
    (Classical.decPred _) Finset.univ
  have hsum1 : (S.card : ℝ) * δ = ∑ _k ∈ S, δ := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ _k ∈ S, δ ≤ ∑ k ∈ S, (P.pts k.succ - P.pts k.castSucc) :=
    Finset.sum_le_sum fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hsum3 : ∑ k ∈ S, (P.pts k.succ - P.pts k.castSucc) ≤
      ∑ k : Fin P.n, (P.pts k.succ - P.pts k.castSucc) :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ P.sub_nonneg_pts k
  have htel : ∑ k : Fin P.n, (P.pts k.succ - P.pts k.castSucc) = b - a := by
    have h := Order.sum_sub_apply_of_endpoints id P.pts_zero P.pts_last
    exact h
  rw [refinableCellCount_def]
  exact hsum1.le.trans (hsum2.trans (hsum3.trans htel.le))

/-- Constructive floor bound on `refinableCellCount δ P` for `0 < δ`. -/
theorem refinableCellCount_le_floor {a b : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (P : IntervalSubdivision a b) :
    refinableCellCount δ P ≤ Nat.floor ((b - a) / δ) :=
  Nat.le_floor ((le_div_iff₀ hδ).mpr (refinableCellCount_mul_le δ P))

/-- Potential increment under cell subdivision: if `0 < δ_unif`, `0 < L`, and cell `k₀` has
length at least `δ_unif`, then `refinableCellCount (δ_unif / (L + 1)) (subdivideCell P k₀ L hL)`
increases `refinableCellCount (δ_unif / (L + 1)) P` by exactly `L`. -/
theorem refinableCellCount_subdivideCell_eq {a b : ℝ} (P : IntervalSubdivision a b)
    (k₀ : Fin P.n) (L : ℕ) (hL : 0 < L) {δ_unif : ℝ} (hδ : 0 < δ_unif)
    (hk₀ : δ_unif ≤ P.pts k₀.succ - P.pts k₀.castSucc) :
    refinableCellCount (δ_unif / ((L : ℝ) + 1)) (subdivideCell P k₀ L hL) =
      refinableCellCount (δ_unif / ((L : ℝ) + 1)) P + L := by
  classical
  let δ_cell := δ_unif / ((L : ℝ) + 1)
  let Sold := @Finset.filter (Fin P.n) (fun k ↦ δ_cell ≤ P.pts k.succ - P.pts k.castSucc)
    (Classical.decPred _) Finset.univ
  let Snew := @Finset.filter (Fin (P.n + L))
    (fun k ↦ δ_cell ≤ (subdivideCell P k₀ L hL).pts k.succ -
      (subdivideCell P k₀ L hL).pts k.castSucc) (Classical.decPred _) Finset.univ
  let Smid : Finset (Fin (P.n + L)) :=
    Finset.univ.filter fun k : Fin (P.n + L) ↦ k₀.val ≤ k.val ∧ k.val ≤ k₀.val + L
  let Sout : Finset (Fin (P.n + L)) := Snew \ Smid
  have hL1_pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hL1_ge : (1 : ℝ) ≤ (L : ℝ) + 1 := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le L)
  have hk₀_mem : k₀ ∈ Sold := by
    simp only [Sold, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (div_le_self hδ.le hL1_ge).trans hk₀
  have hSmid_sub : Smid ⊆ Snew := by
    intro k hk
    simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [Snew, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [subdivideCell_cell_len_mid P k₀ hL hk.1 hk.2]
    exact div_le_div_of_nonneg_right hk₀ hL1_pos.le
  have hpart : Snew.card = Sout.card + Smid.card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
      Finset.sdiff_union_of_subset hSmid_sub]
  have hSmid_card : Smid.card = L + 1 := by
    have hbij : Smid.card = (Finset.univ : Finset (Fin (L + 1))).card := by
      refine Finset.card_bij (fun k hk ↦ ⟨k.val - k₀.val, by
        simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and] at hk; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro m _
        refine ⟨⟨k₀.val + m.val, by have := m.isLt; omega⟩, ?_, Fin.ext (by simp)⟩
        simp only [Smid, Finset.mem_filter, Finset.mem_univ, true_and]
        have := m.isLt; omega
    simpa using hbij
  have hSout_card : Sout.card = (Sold.erase k₀).card := by
    refine Finset.card_bij (fun k _ ↦
      if h : k.val < k₀.val then ⟨k.val, h.trans k₀.isLt⟩
      else ⟨k.val - L, by have := k.isLt; omega⟩) ?_ ?_ ?_
    · intro k hk
      simp only [Sout, Finset.mem_sdiff, Snew, Smid, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and, not_le] at hk
      obtain ⟨hk_len, hk_not_mid⟩ := hk
      rw [Finset.mem_erase, Finset.mem_filter]
      by_cases hlt : k.val < k₀.val
      · simp only [hlt, ↓reduceDIte]
        refine ⟨Fin.ne_of_lt (by simpa [Fin.lt_def] using hlt), Finset.mem_univ _, ?_⟩
        simpa only [subdivideCell_cell_len_left P k₀ hL hlt] using hk_len
      · have hgt : k₀.val + L < k.val := hk_not_mid (not_lt.mp hlt)
        simp only [hlt, ↓reduceDIte]
        refine ⟨Fin.ne_of_gt (by rw [Fin.lt_def]; dsimp only; omega), Finset.mem_univ _, ?_⟩
        simpa only [subdivideCell_cell_len_right P k₀ hL hgt] using hk_len
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Sout, Finset.mem_sdiff, Smid, Finset.mem_filter, Finset.mem_univ,
        true_and, not_and, not_le] at hk₁ hk₂
      by_cases h1 : k₁.val < k₀.val <;> by_cases h2 : k₂.val < k₀.val
      · simp only [h1, h2, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext hv
      · have hgt2 := hk₂.2 (not_lt.mp h2)
        simp only [h1, h2, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      · have hgt1 := hk₁.2 (not_lt.mp h1)
        simp only [h1, h2, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      · have hgt1 := hk₁.2 (not_lt.mp h1); have hgt2 := hk₂.2 (not_lt.mp h2)
        simp only [h1, h2, ↓reduceDIte] at h
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · intro k' hk'
      rw [Finset.mem_erase, Finset.mem_filter] at hk'
      obtain ⟨hne, _, hk'_len⟩ := hk'
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨⟨k'.val, by omega⟩, ?_, ?_⟩
        · simp only [Sout, Finset.mem_sdiff, Snew, Smid, Finset.mem_filter, Finset.mem_univ,
            true_and, not_and, not_le]
          refine ⟨?_, fun hge ↦ absurd hge (not_le.mpr hlt)⟩
          have hklt : (⟨k'.val, by omega⟩ : Fin (P.n + L)).val < k₀.val := hlt
          simpa only [subdivideCell_cell_len_left P k₀ hL hklt] using hk'_len
        · have hklt : (⟨k'.val, by omega⟩ : Fin (P.n + L)).val < k₀.val := hlt
          simp only [hklt, ↓reduceDIte]
      · have hk'_lt : k'.val < P.n := k'.isLt
        refine ⟨⟨k'.val + L, by omega⟩, ?_, ?_⟩
        · simp only [Sout, Finset.mem_sdiff, Snew, Smid, Finset.mem_filter, Finset.mem_univ,
            true_and, not_and, not_le]
          have hgt' : k₀.val + L < (⟨k'.val + L, by omega⟩ : Fin (P.n + L)).val :=
            Nat.add_lt_add_right hgt L
          refine ⟨?_, fun _ ↦ hgt'⟩
          rw [subdivideCell_cell_len_right P k₀ hL hgt']
          have hidx : (⟨(⟨k'.val + L, by omega⟩ : Fin (P.n + L)).val - L, by omega⟩ : Fin P.n) =
              k' := Fin.ext (by simp)
          rw [hidx]; exact hk'_len
        · have hnot : ¬ (⟨k'.val + L, by omega⟩ : Fin (P.n + L)).val < k₀.val := by
            simp only; omega
          simp only [hnot, ↓reduceDIte]; exact Fin.ext (by simp)
  have hSold : Sold.card = (Sold.erase k₀).card + 1 := (Finset.card_erase_add_one hk₀_mem).symm
  change Snew.card = Sold.card + L; omega

end RefinableCellCount

/-! ### Uniform-continuity error thresholds -/

section UniformCellThreshold

/-- Uniform-continuity cell-length threshold: if `g` is continuous on `[a, b]` and `0 < ε`, then
there exists `δ > 0` such that every subinterval `[c, d] ⊆ [a, b]` (`c ≤ d`) of length `< δ`
has total PWL envelope error `underestimatorErr g c d + overestimatorErr g c d ≤ ε`. -/
theorem exists_cell_len_bound_of_continuousOn {g : ℝ → ℝ} {a b ε : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃c d : ℝ⦄, Set.Icc c d ⊆ Set.Icc a b → c ≤ d → d - c < δ →
      underestimatorErr g c d + overestimatorErr g c d ≤ ε := by
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun c d hsub hcd hlen ↦ ?_⟩
  have hosc : ∀ s ∈ Set.Icc c d, ∀ u ∈ Set.Icc c d, |g s - g u| ≤ ε / 2 := by
    intro s hs u hu
    have hdist : dist s u < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hs.2, hu.1], by linarith [hs.1, hu.2]⟩
    have hgd := hmod s (hsub hs) u (hsub hu) hdist
    rw [Real.dist_eq] at hgd
    exact hgd.le
  have hu := underestimatorErr_le_of_oscillation (half_pos hε).le hosc
  have ho := overestimatorErr_le_of_oscillation (half_pos hε).le hosc
  linarith

/-- Common uniform-continuity cell-length threshold across a finite family `D : Fin N → ℝ → ℝ`.
-/
theorem exists_fin_cell_len_bound_of_continuousOn {N : ℕ} {a b : Fin N → ℝ}
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (i : Fin N) ⦃c d : ℝ⦄, Set.Icc c d ⊆ Set.Icc (a i) (b i) → c ≤ d → d - c < δ →
      underestimatorErr (D i) c d + overestimatorErr (D i) c d ≤ ε := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, one_pos, fun i ↦ i.elim0⟩
  · have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hcoord : ∀ i : Fin N, ∃ δ > 0, ∀ ⦃c d : ℝ⦄, Set.Icc c d ⊆ Set.Icc (a i) (b i) →
        c ≤ d → d - c < δ → underestimatorErr (D i) c d + overestimatorErr (D i) c d ≤ ε :=
      fun i ↦ exists_cell_len_bound_of_continuousOn (hD i) hε
    choose δfun hδpos hδbound using hcoord
    let δ := Finset.univ.inf' hne δfun
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδpos i
    refine ⟨δ, hδ_pos, fun i c d hsub hcd hlen ↦ ?_⟩
    exact hδbound i hsub hcd (hlen.trans_le (Finset.inf'_le δfun (Finset.mem_univ i)))

/-- Cell-length lower bound at tolerance-violating MILP cells: if every `[c, d] ⊆ [a, b]`
of length `< δ` has PWL envelope error `≤ ε`, and a feasible MILP tuple on `P` violates
`ε < |g t - d_pw|` with active cell `k₀`, then `δ ≤ P.pts k₀.succ - P.pts k₀.castSucc`. -/
theorem cell_len_ge_of_satisfiesPwlEnvelopeMILP_gt
    {a b : ℝ} {P : IntervalSubdivision a b} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {ε δ : ℝ}
    (hbound : ∀ ⦃c d : ℝ⦄, Set.Icc c d ⊆ Set.Icc a b → c ≤ d → d - c < δ →
      underestimatorErr g c d + overestimatorErr g c d ≤ ε)
    {z : Fin P.n → ℝ} {lam : Fin (P.n + 1) → ℝ} {t d_pw e : ℝ}
    (h : SatisfiesPwlEnvelopeMILP P g z lam t d_pw e) {k₀ : Fin P.n} (hk₀ : z k₀ = 1)
    (hgt : ε < |g t - d_pw|) :
    δ ≤ P.pts k₀.succ - P.pts k₀.castSucc := by
  by_contra hlt
  push Not at hlt
  have hsub : Set.Icc (P.pts k₀.castSucc) (P.pts k₀.succ) ⊆ Set.Icc a b :=
    Set.Icc_subset_Icc (P.pts_mem_Icc k₀.castSucc).1 (P.pts_mem_Icc k₀.succ).2
  have herr := abs_sub_le_of_satisfiesPwlEnvelopeMILP hg h hk₀
  have hle := hbound hsub (P.pts_castSucc_le_succ k₀) hlt
  linarith

end UniformCellThreshold

/-! ### Adaptive MILP refinement step, finite termination, and output guarantees -/

section AdaptiveRefinement

/-- One adaptive PWL refinement step with tolerance `ε` and subdivision factor `L` (`0 < L`):
there exists a MILP-feasible tuple `(t, d_pw, aux, z, lam, e)` with active cells `k i`
(`z i (k i) = 1`) such that at least one component violates `ε < |D i (t i) - d_pw i|`, and
every violating component `i` refines cell `k i` via `subdivideCell (P i) (k i) L hL` while
non-violating components remain unchanged. -/
@[expose]
def IsAdaptiveRefinementStep {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    (D : Fin N → ℝ → ℝ) (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) (ε : ℝ)
    (L : ℕ) (hL : 0 < L) (P P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) : Prop :=
  ∃ (t d_pw : Fin N → ℝ) (aux : Aux) (z : ∀ i : Fin N, Fin (P i).n → ℝ)
    (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e : Fin N → ℝ) (k : ∀ i : Fin N, Fin (P i).n),
    IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e ∧ (∀ i : Fin N, z i (k i) = 1) ∧
    (∃ i : Fin N, ε < |D i (t i) - d_pw i|) ∧ ∀ i : Fin N,
      (ε < |D i (t i) - d_pw i| → P' i = subdivideCell (P i) (k i) L hL) ∧
      (|D i (t i) - d_pw i| ≤ ε → P' i = P i)

/-- Definitional unfolding lemma for `IsAdaptiveRefinementStep`. -/
theorem isAdaptiveRefinementStep_def {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    (D : Fin N → ℝ → ℝ) (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) (ε : ℝ)
    (L : ℕ) (hL : 0 < L) (P P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) :
    IsAdaptiveRefinementStep D C ε L hL P P' =
      (∃ (t d_pw : Fin N → ℝ) (aux : Aux) (z : ∀ i : Fin N, Fin (P i).n → ℝ)
        (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e : Fin N → ℝ) (k : ∀ i : Fin N, Fin (P i).n),
        IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e ∧ (∀ i : Fin N, z i (k i) = 1) ∧
        (∃ i : Fin N, ε < |D i (t i) - d_pw i|) ∧ ∀ i : Fin N,
          (ε < |D i (t i) - d_pw i| → P' i = subdivideCell (P i) (k i) L hL) ∧
          (|D i (t i) - d_pw i| ≤ ε → P' i = P i)) := rfl

/-- Characterization of `IsAdaptiveRefinementStep`. -/
theorem isAdaptiveRefinementStep_iff {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    (D : Fin N → ℝ → ℝ) (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) (ε : ℝ)
    (L : ℕ) (hL : 0 < L) (P P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) :
    IsAdaptiveRefinementStep D C ε L hL P P' ↔
      ∃ (t d_pw : Fin N → ℝ) (aux : Aux) (z : ∀ i : Fin N, Fin (P i).n → ℝ)
        (lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (e : Fin N → ℝ) (k : ∀ i : Fin N, Fin (P i).n),
        IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e ∧ (∀ i : Fin N, z i (k i) = 1) ∧
        (∃ i : Fin N, ε < |D i (t i) - d_pw i|) ∧ ∀ i : Fin N,
          (ε < |D i (t i) - d_pw i| → P' i = subdivideCell (P i) (k i) L hL) ∧
          (|D i (t i) - d_pw i| ≤ ε → P' i = P i) := Iff.rfl

/-- Explicit potential step bound for any adaptive PWL refinement chain given a positive cell-length
modulus `δ > 0` below which every cell `[c, d] ⊆ [a i, b i]` has total envelope error at most `ε`.
-/
theorem adaptiveRefinement_step_bound_of_modulus
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) {ε : ℝ} {L : ℕ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ (i : Fin N) ⦃c d : ℝ⦄, Set.Icc c d ⊆ Set.Icc (a i) (b i) → c ≤ d → d - c < δ →
      underestimatorErr (D i) c d + overestimatorErr (D i) c d ≤ ε)
    (P : ℕ → ∀ i : Fin N, IntervalSubdivision (a i) (b i)) (R : ℕ)
    (hchain : ∀ r : ℕ, r < R → IsAdaptiveRefinementStep D C ε L hL (P r) (P (r + 1))) :
    let B : ℕ := ∑ i : Fin N, Nat.floor ((b i - a i) * ((L : ℝ) + 1) / δ)
    (∀ r : ℕ, r < R → (∑ i : Fin N, refinableCellCount (δ / ((L : ℝ) + 1)) (P r i)) + L ≤
      ∑ i : Fin N, refinableCellCount (δ / ((L : ℝ) + 1)) (P (r + 1) i)) ∧
    (∀ r : ℕ, r ≤ R → ∑ i : Fin N, refinableCellCount (δ / ((L : ℝ) + 1)) (P r i) ≤ B) ∧
    R * L ≤ B ∧ R ≤ B := by
  intro B
  let δ_cell := δ / ((L : ℝ) + 1)
  have hδ_cell_pos : 0 < δ_cell := div_pos hδ (by positivity)
  have hstep : ∀ r : ℕ, r < R → (∑ i : Fin N, refinableCellCount δ_cell (P r i)) + L ≤
      ∑ i : Fin N, refinableCellCount δ_cell (P (r + 1) i) := by
    intro r hr
    obtain ⟨t, d_pw, aux, z, lam, e, k, hmilp, hk, ⟨i₀, hi₀⟩, hbranch⟩ := hchain r hr
    have hcoord_le : ∀ i : Fin N,
        refinableCellCount δ_cell (P r i) ≤ refinableCellCount δ_cell (P (r + 1) i) := fun i ↦ by
      rcases lt_or_ge ε |D i (t i) - d_pw i| with hgt | hle
      · rw [(hbranch i).1 hgt]
        have hlen := cell_len_ge_of_satisfiesPwlEnvelopeMILP_gt (hD i) (hbound i)
          (hmilp.1 i) (hk i) hgt
        rw [refinableCellCount_subdivideCell_eq (P r i) (k i) L hL hδ hlen]
        exact Nat.le_add_right _ _
      · rw [(hbranch i).2 hle]
    have hi₀_eq : refinableCellCount δ_cell (P (r + 1) i₀) =
        refinableCellCount δ_cell (P r i₀) + L := by
      rw [(hbranch i₀).1 hi₀]
      have hlen := cell_len_ge_of_satisfiesPwlEnvelopeMILP_gt (hD i₀) (hbound i₀)
        (hmilp.1 i₀) (hk i₀) hi₀
      exact refinableCellCount_subdivideCell_eq (P r i₀) (k i₀) L hL hδ hlen
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ refinableCellCount δ_cell (P r i))
      (Finset.mem_univ i₀), ← Finset.add_sum_erase Finset.univ
      (fun i ↦ refinableCellCount δ_cell (P (r + 1) i)) (Finset.mem_univ i₀), hi₀_eq]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, refinableCellCount δ_cell (P r i) ≤
        ∑ i ∈ Finset.univ.erase i₀, refinableCellCount δ_cell (P (r + 1) i) :=
      Finset.sum_le_sum fun i _ ↦ hcoord_le i
    omega
  have hub : ∀ Q : ∀ i : Fin N, IntervalSubdivision (a i) (b i),
      ∑ i : Fin N, refinableCellCount δ_cell (Q i) ≤ B := fun Q ↦
    Finset.sum_le_sum fun i _ ↦ by
      have hfl := refinableCellCount_le_floor hδ_cell_pos (Q i)
      have hdiv : (b i - a i) / δ_cell = (b i - a i) * ((L : ℝ) + 1) / δ := by
        dsimp only [δ_cell]; field_simp
      rwa [← hdiv]
  have hmul : ∀ r : ℕ, r ≤ R → (∑ i : Fin N, refinableCellCount δ_cell (P 0 i)) + r * L ≤
      ∑ i : Fin N, refinableCellCount δ_cell (P r i) := by
    intro r hr; induction r with
    | zero => simp
    | succ m ih =>
      have hmR : m < R := hr; have ihm := ih (Nat.le_of_lt hmR); have hsm := hstep m hmR
      rw [Nat.succ_mul]; omega
  have hRL : R * L ≤ B := by have h1 := hmul R le_rfl; have h2 := hub (P R); omega
  exact ⟨hstep, fun r _ ↦ hub (P r), hRL, (Nat.le_mul_of_pos_right R hL).trans hRL⟩

/-- Finite termination step bound for adaptive PWL refinement: for continuous `D i`,
`0 < ε`, and `0 < L`, there exist a uniform-continuity threshold `δ > 0` and an explicit step
bound `B = ∑ i, Nat.floor ((b i - a i) * (L + 1) / δ)` such that every adaptive refinement chain
strictly increases the constructive cell-count potential `∑ i, refinableCellCount (δ / (L + 1))`
by at least `L` per step while remaining bounded above by `B`, forcing `R * L ≤ B` and `R ≤ B`. -/
theorem adaptiveRefinement_step_bound
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L) :
    ∃ δ > 0, let B : ℕ := ∑ i : Fin N, Nat.floor ((b i - a i) * ((L : ℝ) + 1) / δ)
      ∀ (P : ℕ → ∀ i : Fin N, IntervalSubdivision (a i) (b i)) (R : ℕ),
        (∀ r : ℕ, r < R → IsAdaptiveRefinementStep D C ε L hL (P r) (P (r + 1))) →
        (∀ r : ℕ, r < R → (∑ i : Fin N, refinableCellCount (δ / ((L : ℝ) + 1)) (P r i)) + L ≤
          ∑ i : Fin N, refinableCellCount (δ / ((L : ℝ) + 1)) (P (r + 1) i)) ∧
        (∀ r : ℕ, r ≤ R → ∑ i : Fin N, refinableCellCount (δ / ((L : ℝ) + 1)) (P r i) ≤ B) ∧
        R * L ≤ B ∧ R ≤ B := by
  obtain ⟨δ, hδ, hbound⟩ := exists_fin_cell_len_bound_of_continuousOn hD hε
  exact ⟨δ, hδ, fun P R hchain ↦
    adaptiveRefinement_step_bound_of_modulus hD C hL hδ hbound P R hchain⟩

/-- Impossibility of an infinite adaptive refinement sequence when `0 < ε` and `0 < L`. -/
theorem not_infinite_adaptiveRefinement
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) {ε : ℝ} (hε : 0 < ε)
    {L : ℕ} (hL : 0 < L)
    (P : ℕ → ∀ i : Fin N, IntervalSubdivision (a i) (b i)) :
    ¬ ∀ r : ℕ, IsAdaptiveRefinementStep D C ε L hL (P r) (P (r + 1)) := by
  intro hinf
  obtain ⟨δ, -, hres⟩ := adaptiveRefinement_step_bound hD C hε hL
  let B := ∑ i : Fin N, Nat.floor ((b i - a i) * ((L : ℝ) + 1) / δ)
  have hB : B + 1 ≤ B := (hres P (B + 1) fun r _ ↦ hinf r).2.2.2
  omega

/-- If no adaptive refinement step exists out of `P`, then every MILP-feasible point over `P`
already satisfies the componentwise tolerance `|D i (t i) - d_pw i| ≤ ε`. -/
theorem forall_abs_sub_le_of_not_isAdaptiveRefinementStep
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {P : ∀ i : Fin N, IntervalSubdivision (a i) (b i)}
    {D : Fin N → ℝ → ℝ} {C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)}
    {ε : ℝ} {L : ℕ} (hL : 0 < L)
    (hstop : ¬ ∃ P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i),
      IsAdaptiveRefinementStep D C ε L hL P P')
    {t d_pw : Fin N → ℝ} {aux : Aux}
    {z : ∀ i : Fin N, Fin (P i).n → ℝ} {lam : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ}
    {e : Fin N → ℝ} (hmilp : IsMilpPwlRelaxFeasible P D C t d_pw aux z lam e) :
    ∀ i : Fin N, |D i (t i) - d_pw i| ≤ ε := by
  classical
  by_contra hnot
  push Not at hnot
  have hact : ∀ i : Fin N, ∃ k : Fin (P i).n, z i k = 1 := fun i ↦ by
    obtain ⟨k, ⟨hk, _⟩, _⟩ := existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP (hmilp.1 i)
    exact ⟨k, hk⟩
  choose k hk using hact
  let P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i) := fun i ↦
    if ε < |D i (t i) - d_pw i| then subdivideCell (P i) (k i) L hL else P i
  refine hstop ⟨P', t, d_pw, aux, z, lam, e, k, hmilp, hk, hnot, fun i ↦ ⟨?_, ?_⟩⟩
  · intro hgt; dsimp only [P']; simp only [hgt, ↓reduceIte]
  · intro hle; dsimp only [P']; simp only [not_lt.mpr hle, ↓reduceIte]

/-- One optimal-iterate adaptive PWL refinement step with objective weights `c_t, c_d : Fin N → ℝ`,
tolerance `ε`, and subdivision factor `L` (`0 < L`): there exists a globally optimal MILP
relaxation tuple `(tStar, dStar, auxStar, zStar, lamStar, eStar)` on `P` with active cells `k i`
(`zStar i (k i) = 1`) such that at least one component violates `ε < |D i (tStar i) - dStar i|`,
and `P'` refines every violating active cell via `subdivideCell (P i) (k i) L hL` while keeping
non-violating components unchanged. -/
@[expose]
def IsOptimalAdaptiveRefinementStep {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    (D : Fin N → ℝ → ℝ) (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux))
    (c_t c_d : Fin N → ℝ) (ε : ℝ) (L : ℕ) (hL : 0 < L)
    (P P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) : Prop :=
  ∃ (tStar dStar : Fin N → ℝ) (auxStar : Aux) (zStar : ∀ i : Fin N, Fin (P i).n → ℝ)
    (lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (eStar : Fin N → ℝ)
    (k : ∀ i : Fin N, Fin (P i).n),
    IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar ∧
    (∀ i : Fin N, zStar i (k i) = 1) ∧
    (∃ i : Fin N, ε < |D i (tStar i) - dStar i|) ∧ ∀ i : Fin N,
      (ε < |D i (tStar i) - dStar i| → P' i = subdivideCell (P i) (k i) L hL) ∧
      (|D i (tStar i) - dStar i| ≤ ε → P' i = P i)

/-- Definitional unfolding lemma for `IsOptimalAdaptiveRefinementStep`. -/
theorem isOptimalAdaptiveRefinementStep_def {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    (D : Fin N → ℝ → ℝ) (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux))
    (c_t c_d : Fin N → ℝ) (ε : ℝ) (L : ℕ) (hL : 0 < L)
    (P P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) :
    IsOptimalAdaptiveRefinementStep D C c_t c_d ε L hL P P' =
      (∃ (tStar dStar : Fin N → ℝ) (auxStar : Aux) (zStar : ∀ i : Fin N, Fin (P i).n → ℝ)
        (lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (eStar : Fin N → ℝ)
        (k : ∀ i : Fin N, Fin (P i).n),
        IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar ∧
        (∀ i : Fin N, zStar i (k i) = 1) ∧
        (∃ i : Fin N, ε < |D i (tStar i) - dStar i|) ∧ ∀ i : Fin N,
          (ε < |D i (tStar i) - dStar i| → P' i = subdivideCell (P i) (k i) L hL) ∧
          (|D i (tStar i) - dStar i| ≤ ε → P' i = P i)) := rfl

/-- Characterization of `IsOptimalAdaptiveRefinementStep`. -/
theorem isOptimalAdaptiveRefinementStep_iff {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    (D : Fin N → ℝ → ℝ) (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux))
    (c_t c_d : Fin N → ℝ) (ε : ℝ) (L : ℕ) (hL : 0 < L)
    (P P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) :
    IsOptimalAdaptiveRefinementStep D C c_t c_d ε L hL P P' ↔
      ∃ (tStar dStar : Fin N → ℝ) (auxStar : Aux) (zStar : ∀ i : Fin N, Fin (P i).n → ℝ)
        (lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ) (eStar : Fin N → ℝ)
        (k : ∀ i : Fin N, Fin (P i).n),
        IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar ∧
        (∀ i : Fin N, zStar i (k i) = 1) ∧
        (∃ i : Fin N, ε < |D i (tStar i) - dStar i|) ∧ ∀ i : Fin N,
          (ε < |D i (tStar i) - dStar i| → P' i = subdivideCell (P i) (k i) L hL) ∧
          (|D i (tStar i) - dStar i| ≤ ε → P' i = P i) := Iff.rfl

/-- Every optimal-iterate adaptive refinement step is in particular a feasible adaptive refinement
step. -/
theorem IsOptimalAdaptiveRefinementStep.to_isAdaptiveRefinementStep
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {D : Fin N → ℝ → ℝ} {C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)}
    {c_t c_d : Fin N → ℝ} {ε : ℝ} {L : ℕ} {hL : 0 < L}
    {P P' : ∀ i : Fin N, IntervalSubdivision (a i) (b i)}
    (h : IsOptimalAdaptiveRefinementStep D C c_t c_d ε L hL P P') :
    IsAdaptiveRefinementStep D C ε L hL P P' := by
  obtain ⟨tStar, dStar, auxStar, zStar, lamStar, eStar, k, hOpt, hk, hviol, hupd⟩ := h
  exact ⟨tStar, dStar, auxStar, zStar, lamStar, eStar, k, hOpt.1, hk, hviol, hupd⟩

/-- Explicit step bound for optimal-iterate adaptive refinement chains. -/
theorem optimalAdaptiveRefinement_step_bound
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) (c_t c_d : Fin N → ℝ)
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L) :
    ∃ δ > 0, let B : ℕ := ∑ i : Fin N, Nat.floor ((b i - a i) * ((L : ℝ) + 1) / δ)
      ∀ (P : ℕ → ∀ i : Fin N, IntervalSubdivision (a i) (b i)) (R : ℕ),
        (∀ r : ℕ, r < R → IsOptimalAdaptiveRefinementStep D C c_t c_d ε L hL (P r) (P (r + 1))) →
        R * L ≤ B ∧ R ≤ B := by
  obtain ⟨δ, hδ, hres⟩ := adaptiveRefinement_step_bound hD C hε hL
  exact ⟨δ, hδ, fun P R hchain ↦
    (hres P R fun r hr ↦ (hchain r hr).to_isAdaptiveRefinementStep).2.2⟩

/-- Impossibility of an infinite optimal-iterate adaptive refinement sequence when `0 < ε` and
`0 < L`. -/
theorem not_infinite_optimalAdaptiveRefinement
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    (C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)) (c_t c_d : Fin N → ℝ)
    {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L)
    (P : ℕ → ∀ i : Fin N, IntervalSubdivision (a i) (b i)) :
    ¬ ∀ r : ℕ, IsOptimalAdaptiveRefinementStep D C c_t c_d ε L hL (P r) (P (r + 1)) :=
  fun hinf ↦ not_infinite_adaptiveRefinement hD C hε hL P
    fun r ↦ (hinf r).to_isAdaptiveRefinementStep

/-- Output optimality and approximation guarantees for an optimal MILP relaxation tuple
`(tStar, dStar, auxStar, zStar, lamStar, eStar)` satisfying the componentwise stopping tolerance
`∀ i, |D i (tStar i) - dStar i| ≤ ε`:
1. `pwlLinearObj c_t c_d tStar dStar` lower-bounds `pwlLinearObj c_t c_d t₀ (fun i ↦ D i (t₀ i))`
   for every MINLP-feasible `(t₀, aux₀)`, and
2. `|pwlLinearObj c_t c_d tStar (fun i ↦ D i (tStar i)) - pwlLinearObj c_t c_d tStar dStar| ≤
   (∑ i : Fin N, |c_d i|) * ε`. -/
theorem adaptiveRefinement_ensure_bounds
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {P : ∀ i : Fin N, IntervalSubdivision (a i) (b i)}
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    {C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)} (c_t c_d : Fin N → ℝ)
    {tStar dStar : Fin N → ℝ} {auxStar : Aux}
    {zStar : ∀ i : Fin N, Fin (P i).n → ℝ}
    {lamStar : ∀ i : Fin N, Fin ((P i).n + 1) → ℝ} {eStar : Fin N → ℝ}
    (hOpt : IsOptimalMilpPwlRelax P D C c_t c_d tStar dStar auxStar zStar lamStar eStar)
    {ε : ℝ} (hterm : ∀ i : Fin N, |D i (tStar i) - dStar i| ≤ ε) :
    (∀ (t₀ : Fin N → ℝ) (aux₀ : Aux), IsMinlpFeasible a b D C t₀ aux₀ →
      pwlLinearObj c_t c_d tStar dStar ≤ pwlLinearObj c_t c_d t₀ (fun i ↦ D i (t₀ i))) ∧
    (|pwlLinearObj c_t c_d tStar (fun i ↦ D i (tStar i)) -
        pwlLinearObj c_t c_d tStar dStar| ≤ (∑ i : Fin N, |c_d i|) * ε) := by
  refine ⟨fun t₀ aux₀ hfeas ↦ milpPwlRelax_obj_le_minlp_obj hD hOpt hfeas, ?_⟩
  have hdiff : pwlLinearObj c_t c_d tStar (fun i ↦ D i (tStar i)) -
      pwlLinearObj c_t c_d tStar dStar = ∑ i : Fin N, c_d i * (D i (tStar i) - dStar i) := by
    simp only [pwlLinearObj_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiff, Finset.sum_mul]
  calc |∑ i : Fin N, c_d i * (D i (tStar i) - dStar i)|
      ≤ ∑ i : Fin N, |c_d i * (D i (tStar i) - dStar i)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin N, |c_d i| * |D i (tStar i) - dStar i| :=
      Finset.sum_congr rfl fun i _ ↦ abs_mul (c_d i) _
    _ ≤ ∑ i : Fin N, |c_d i| * ε :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (abs_nonneg (c_d i))

/-- Complete end-to-end adaptive MILP refinement existence, finite termination, and output
guarantees: when each `D i` is continuous on `[a i, b i]`, the projected coupling constraint set
`{ (t, d_pw) | ∃ aux, (t, d_pw, aux) ∈ C }` is closed, the exact MINLP is feasible, `0 < ε`, and
`0 < L`, starting from any initial subdivision family `P₀` there exist a finite iteration count
`R`, an optimal-iterate refinement sequence `P` with `P 0 = P₀` and `R` bounded by
`∑ i, ⌊(b i - a i)(L + 1)/δ⌋` for every uniform-continuity threshold `δ > 0`, and a globally
optimal MILP solution `(tStar, dStar, auxStar, zStar, lamStar, eStar)` on `P R` satisfying the
componentwise tolerance `≤ ε`, the global MINLP lower bound, and the objective discrepancy bound
`≤ (∑ i, |c_d i|) * ε`. -/
theorem exists_terminating_optimalAdaptiveRefinement
    {N : ℕ} {Aux : Type*} {a b : Fin N → ℝ}
    {D : Fin N → ℝ → ℝ} (hD : ∀ i : Fin N, ContinuousOn (D i) (Set.Icc (a i) (b i)))
    {C : Set ((Fin N → ℝ) × (Fin N → ℝ) × Aux)}
    (hC_closed :
      IsClosed { p : (Fin N → ℝ) × (Fin N → ℝ) | ∃ aux : Aux, (p.1, p.2, aux) ∈ C })
    (hfeas₀ : ∃ (t₀ : Fin N → ℝ) (aux₀ : Aux), IsMinlpFeasible a b D C t₀ aux₀)
    (c_t c_d : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 0 < L)
    (P₀ : ∀ i : Fin N, IntervalSubdivision (a i) (b i)) :
    ∃ (R : ℕ) (P : ℕ → ∀ i : Fin N, IntervalSubdivision (a i) (b i))
      (tStar dStar : Fin N → ℝ) (auxStar : Aux)
      (zStar : ∀ i : Fin N, Fin (P R i).n → ℝ)
      (lamStar : ∀ i : Fin N, Fin ((P R i).n + 1) → ℝ)
      (eStar : Fin N → ℝ),
      P 0 = P₀ ∧
      (∀ r : ℕ, r < R →
        IsOptimalAdaptiveRefinementStep D C c_t c_d ε L hL (P r) (P (r + 1))) ∧
      (∀ ⦃δ : ℝ⦄, 0 < δ →
        (∀ (i : Fin N) ⦃c d : ℝ⦄, Set.Icc c d ⊆ Set.Icc (a i) (b i) → c ≤ d → d - c < δ →
          underestimatorErr (D i) c d + overestimatorErr (D i) c d ≤ ε) →
        R ≤ ∑ i : Fin N, Nat.floor ((b i - a i) * ((L : ℝ) + 1) / δ)) ∧
      IsOptimalMilpPwlRelax (P R) D C c_t c_d tStar dStar auxStar zStar lamStar eStar ∧
      (∀ i : Fin N, |D i (tStar i) - dStar i| ≤ ε) ∧
      (∀ (t₀ : Fin N → ℝ) (aux₀ : Aux), IsMinlpFeasible a b D C t₀ aux₀ →
        pwlLinearObj c_t c_d tStar dStar ≤
          pwlLinearObj c_t c_d t₀ (fun i ↦ D i (t₀ i))) ∧
      (|pwlLinearObj c_t c_d tStar (fun i ↦ D i (tStar i)) -
          pwlLinearObj c_t c_d tStar dStar| ≤ (∑ i : Fin N, |c_d i|) * ε) := by
  classical
  let Grid := ∀ i : Fin N, IntervalSubdivision (a i) (b i)
  have hexOpt : ∀ Q : Grid, ∃ (tStar dStar : Fin N → ℝ) (auxStar : Aux)
      (zStar : ∀ i : Fin N, Fin (Q i).n → ℝ) (lamStar : ∀ i : Fin N, Fin ((Q i).n + 1) → ℝ)
      (eStar : Fin N → ℝ),
      IsOptimalMilpPwlRelax Q D C c_t c_d tStar dStar auxStar zStar lamStar eStar :=
    fun Q ↦ exists_isOptimalMilpPwlRelax Q hD hC_closed c_t c_d hfeas₀
  choose tOpt dOpt auxOpt zOpt lamOpt eOpt hOpt using hexOpt
  have hexAct : ∀ (Q : Grid) (i : Fin N), ∃ k : Fin (Q i).n, zOpt Q i k = 1 := fun Q i ↦ by
    obtain ⟨k, ⟨hk, _⟩, _⟩ := existsUnique_activeCell_of_satisfiesPwlEnvelopeMILP ((hOpt Q).1.1 i)
    exact ⟨k, hk⟩
  choose kOpt hkOpt using hexAct
  let nextGrid : Grid → Grid := fun Q i ↦
    if ε < |D i (tOpt Q i) - dOpt Q i| then subdivideCell (Q i) (kOpt Q i) L hL else Q i
  have hstep_next : ∀ Q : Grid, (∃ i : Fin N, ε < |D i (tOpt Q i) - dOpt Q i|) →
      IsOptimalAdaptiveRefinementStep D C c_t c_d ε L hL Q (nextGrid Q) := fun Q hviol ↦
    ⟨tOpt Q, dOpt Q, auxOpt Q, zOpt Q, lamOpt Q, eOpt Q, kOpt Q, hOpt Q, hkOpt Q, hviol,
      fun i ↦ ⟨fun hgt ↦ by dsimp only [nextGrid]; simp only [hgt, ↓reduceIte],
        fun hle ↦ by dsimp only [nextGrid]; simp only [not_lt.mpr hle, ↓reduceIte]⟩⟩
  let P : ℕ → Grid := Nat.rec P₀ fun _ Q ↦ nextGrid Q
  have hexStop : ∃ r : ℕ, ∀ i : Fin N, |D i (tOpt (P r) i) - dOpt (P r) i| ≤ ε := by
    by_contra hnoStop
    push Not at hnoStop
    exact not_infinite_adaptiveRefinement hD C hε hL P
      fun r ↦ (hstep_next (P r) (hnoStop r)).to_isAdaptiveRefinementStep
  let R : ℕ := Nat.find hexStop
  have hterm : ∀ i : Fin N, |D i (tOpt (P R) i) - dOpt (P R) i| ≤ ε := Nat.find_spec hexStop
  have hchain : ∀ r : ℕ, r < R →
      IsOptimalAdaptiveRefinementStep D C c_t c_d ε L hL (P r) (P (r + 1)) := fun r hr ↦ by
    have hnot := Nat.find_min hexStop hr
    push Not at hnot
    exact hstep_next (P r) hnot
  have hR_le : ∀ ⦃δ : ℝ⦄, 0 < δ →
      (∀ (i : Fin N) ⦃c d : ℝ⦄, Set.Icc c d ⊆ Set.Icc (a i) (b i) → c ≤ d → d - c < δ →
        underestimatorErr (D i) c d + overestimatorErr (D i) c d ≤ ε) →
      R ≤ ∑ i : Fin N, Nat.floor ((b i - a i) * ((L : ℝ) + 1) / δ) := fun δ hδ hbd ↦
    (adaptiveRefinement_step_bound_of_modulus hD C hL hδ hbd P R
      fun r hr ↦ (hchain r hr).to_isAdaptiveRefinementStep).2.2.2
  have hens := adaptiveRefinement_ensure_bounds hD c_t c_d (hOpt (P R)) hterm
  exact ⟨R, P, tOpt (P R), dOpt (P R), auxOpt (P R), zOpt (P R), lamOpt (P R), eOpt (P R),
    rfl, hchain, hR_le, hOpt (P R), hterm, hens.1, hens.2⟩

end AdaptiveRefinement

/-! ### Sharpness and concrete example -/

section Witnesses

private lemma cellInterpolant_sq_lt {a b : ℝ} (hab : a < b) (t : ℝ) :
    cellInterpolant (fun x : ℝ ↦ x ^ 2) a b t = (a + b) * t - a * b := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [cellInterpolant_eq_convex, one_sub_div hne, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  have hnum : (b - a - (t - a)) * a ^ 2 + (t - a) * b ^ 2 = (b - a) * ((a + b) * t - a * b) := by
    ring
  rw [hnum, mul_div_cancel_left₀ _ hne]

private lemma underestimatorErr_sq_lt {a b : ℝ} (hab : a < b) :
    underestimatorErr (fun x : ℝ ↦ x ^ 2) a b = 0 := by
  have hg : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Icc a b) := by fun_prop
  refine le_antisymm ?_ (underestimatorErr_nonneg hab.le hg)
  rw [underestimatorErr_le_iff hab.le hg]; intro t ht; rw [cellInterpolant_sq_lt hab t]
  linarith [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]

private lemma overestimatorErr_sq_lt {a b : ℝ} (hab : a < b) :
    overestimatorErr (fun x : ℝ ↦ x ^ 2) a b = (b - a) ^ 2 / 4 := by
  have hg : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Icc a b) := by fun_prop
  refine le_antisymm ?_ ?_
  · rw [overestimatorErr_le_iff hab.le hg]; intro t _; rw [cellInterpolant_sq_lt hab t]
    linarith [sq_nonneg (t - (a + b) / 2)]
  · have hle := cellInterpolant_sub_le_overestimatorErr hg
      (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Set.Icc a b)
    rw [cellInterpolant_sq_lt hab ((a + b) / 2)] at hle; linarith

/- Concrete sanity check on `[0, 2]` for `g t = t ^ 2` with `L = 1` and `ε = 1 / 4`: the initial
2-cell subdivision `P₀` (`![0, 1, 2]`) has `overestimatorErr = 1 / 4 ≤ ε` on both cells, and
subdividing cell `0` with `L = 1` produces a 3-cell subdivision `P₁` (`![0, 1 / 2, 1, 2]`) whose
two new subcells have halved length `1 / 2` and quartered overestimator error `1 / 16`, while
`refinableCellCount (1 / 2) P₁ = refinableCellCount (1 / 2) P₀ + 1 = 3`. -/
example :
    let P₀ : IntervalSubdivision 0 2 :=
      ⟨2, by decide, ![0, 1, 2],
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), rfl, rfl⟩
    let P₁ := subdivideCell P₀ 0 1 Nat.one_pos
    let g : ℝ → ℝ := fun x ↦ x ^ 2
    P₁.n = 3 ∧
    P₁.pts 0 = 0 ∧ P₁.pts 1 = 1 / 2 ∧ P₁.pts 2 = 1 ∧ P₁.pts 3 = 2 ∧
    overestimatorErr g (P₀.pts 0) (P₀.pts 1) = 1 / 4 ∧
    overestimatorErr g (P₁.pts 0) (P₁.pts 1) = 1 / 16 ∧
    overestimatorErr g (P₁.pts 1) (P₁.pts 2) = 1 / 16 ∧
    overestimatorErr g (P₁.pts 2) (P₁.pts 3) = 1 / 4 ∧
    refinableCellCount (1 / 2 : ℝ) P₀ = 2 ∧
    refinableCellCount (1 / 2 : ℝ) P₁ = refinableCellCount (1 / 2 : ℝ) P₀ + 1 := by
  dsimp only
  let P₀ : IntervalSubdivision 0 2 :=
    ⟨2, by decide, ![0, 1, 2],
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), rfl, rfl⟩
  let P₁ := subdivideCell P₀ 0 1 Nat.one_pos
  have hp0 : (subdivideCell P₀ 0 1 Nat.one_pos).pts (0 : Fin 4) = 0 := by
    rw [subdivideCell_pts_left P₀ 0 Nat.one_pos (j := (0 : Fin 4)) (by decide)]; rfl
  have hp1 : (subdivideCell P₀ 0 1 Nat.one_pos).pts (1 : Fin 4) = 1 / 2 := by
    rw [subdivideCell_pts_mid P₀ 0 Nat.one_pos (j := (1 : Fin 4)) (by decide) (by decide)]
    norm_num [P₀]
  have hp2 : (subdivideCell P₀ 0 1 Nat.one_pos).pts (2 : Fin 4) = 1 := by
    rw [subdivideCell_pts_right P₀ 0 Nat.one_pos (j := (2 : Fin 4)) (by decide)]; rfl
  have hp3 : (subdivideCell P₀ 0 1 Nat.one_pos).pts (3 : Fin 4) = 2 := by
    rw [subdivideCell_pts_right P₀ 0 Nat.one_pos (j := (3 : Fin 4)) (by decide)]; rfl
  have he0 : overestimatorErr (fun x : ℝ ↦ x ^ 2) (P₀.pts 0) (P₀.pts 1) = 1 / 4 := by
    change overestimatorErr (fun x : ℝ ↦ x ^ 2) 0 1 = 1 / 4
    rw [overestimatorErr_sq_lt (by norm_num)]; norm_num
  have he10 : overestimatorErr (fun x : ℝ ↦ x ^ 2) (P₁.pts 0) (P₁.pts 1) = 1 / 16 := by
    change overestimatorErr (fun x : ℝ ↦ x ^ 2)
      ((subdivideCell P₀ 0 1 Nat.one_pos).pts (0 : Fin 4))
      ((subdivideCell P₀ 0 1 Nat.one_pos).pts (1 : Fin 4)) = 1 / 16
    rw [hp0, hp1, overestimatorErr_sq_lt (by norm_num)]; norm_num
  have he11 : overestimatorErr (fun x : ℝ ↦ x ^ 2) (P₁.pts 1) (P₁.pts 2) = 1 / 16 := by
    change overestimatorErr (fun x : ℝ ↦ x ^ 2)
      ((subdivideCell P₀ 0 1 Nat.one_pos).pts (1 : Fin 4))
      ((subdivideCell P₀ 0 1 Nat.one_pos).pts (2 : Fin 4)) = 1 / 16
    rw [hp1, hp2, overestimatorErr_sq_lt (by norm_num)]; norm_num
  have he12 : overestimatorErr (fun x : ℝ ↦ x ^ 2) (P₁.pts 2) (P₁.pts 3) = 1 / 4 := by
    change overestimatorErr (fun x : ℝ ↦ x ^ 2)
      ((subdivideCell P₀ 0 1 Nat.one_pos).pts (2 : Fin 4))
      ((subdivideCell P₀ 0 1 Nat.one_pos).pts (3 : Fin 4)) = 1 / 4
    rw [hp2, hp3, overestimatorErr_sq_lt (by norm_num)]; norm_num
  have hrc0 : refinableCellCount (1 / 2 : ℝ) P₀ = 2 := by
    classical
    have hfilt : @Finset.filter (Fin P₀.n)
        (fun k ↦ (1 / 2 : ℝ) ≤ P₀.pts k.succ - P₀.pts k.castSucc)
        (Classical.decPred _) Finset.univ = Finset.univ := by
      ext k; fin_cases k <;> simp [P₀] <;> norm_num
    rw [refinableCellCount_def, hfilt, Finset.card_univ]; rfl
  have hrc_eq : refinableCellCount (1 / 2 : ℝ) P₁ = refinableCellCount (1 / 2 : ℝ) P₀ + 1 := by
    have hcell0 : (1 : ℝ) ≤ P₀.pts (0 : Fin 2).succ - P₀.pts (0 : Fin 2).castSucc := by
      change (1 : ℝ) ≤ 1 - 0; norm_num
    have h := refinableCellCount_subdivideCell_eq P₀ 0 1 Nat.one_pos (by norm_num : (0 : ℝ) < 1)
      hcell0
    norm_num at h; exact h
  exact ⟨rfl, hp0, hp1, hp2, hp3, he0, he10, he11, he12, hrc0, hrc_eq⟩

private lemma exists_nondeg_cell_of_lt {a b : ℝ} (hab : a < b) (P : IntervalSubdivision a b) :
    ∃ k : Fin P.n, P.pts k.castSucc < P.pts k.succ := by
  by_contra hnone; push Not at hnone
  have hsum : ∑ k : Fin P.n, (P.pts k.succ - P.pts k.castSucc) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ le_antisymm (sub_nonpos.mpr (hnone k)) (P.sub_nonneg_pts k)
  have htel := Order.sum_sub_apply_of_endpoints id P.pts_zero P.pts_last
  dsimp only [id] at htel; linarith

private noncomputable def zeroTolStep {a b : ℝ} (hab : a < b) (P : IntervalSubdivision a b) :
    IntervalSubdivision a b :=
  subdivideCell P (Classical.choose (exists_nondeg_cell_of_lt hab P)) 1 Nat.one_pos

private lemma sum_midpoint_weights {n : ℕ} (k₀ : Fin n) (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1),
      (if j = k₀.castSucc then (1 / 2 : ℝ) else if j = k₀.succ then 1 / 2 else 0) * f j =
      (1 / 2 : ℝ) * f k₀.castSucc + (1 / 2 : ℝ) * f k₀.succ := by
  classical
  have hne : k₀.castSucc ≠ k₀.succ := Fin.ne_of_lt k₀.castSucc_lt_succ
  rw [← Finset.sum_subset (s₁ := {k₀.castSucc, k₀.succ}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair hne]; simp only [↓reduceIte, ite_eq_right hne.symm]
  · intro j _ hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp only [ite_eq_right hj.1, ite_eq_right hj.2, zero_mul]

private lemma sum_indicator_mul {n : ℕ} (k₀ : Fin n) (w : Fin n → ℝ) :
    ∑ j : Fin n, w j * (if j = k₀ then (1 : ℝ) else 0) = w k₀ := by
  classical
  calc ∑ j : Fin n, w j * (if j = k₀ then (1 : ℝ) else 0)
      = w k₀ * (if k₀ = k₀ then 1 else 0) :=
        Finset.sum_eq_single k₀ (fun j _ hj ↦ by rw [ite_eq_right hj, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ k₀) h)
    _ = w k₀ := by simp

/-- Sharpness witness when `ε = 0`: for strictly convex `g t = t ^ 2`, every nondegenerate
cell `[c, d]` (`c < d`) has `overestimatorErr g c d = (d - c) ^ 2 / 4 > 0` and strictly positive
midpoint error `0 < |((c + d) / 2) ^ 2 - cellInterpolant g c d ((c + d) / 2)|`; consequently, at
tolerance `ε = 0` an infinite adaptive refinement sequence exists on `[0, 2]`. -/
theorem not_terminates_at_zero_tol :
    (∀ ⦃c d : ℝ⦄, c < d →
      overestimatorErr (fun x : ℝ ↦ x ^ 2) c d = (d - c) ^ 2 / 4 ∧
      0 < overestimatorErr (fun x : ℝ ↦ x ^ 2) c d ∧
      0 < |((c + d) / 2) ^ 2 - cellInterpolant (fun x : ℝ ↦ x ^ 2) c d ((c + d) / 2)|) ∧
    ∃ P : ℕ → ∀ _ : Fin 1, IntervalSubdivision 0 2,
      ∀ r : ℕ, IsAdaptiveRefinementStep (fun (_ : Fin 1) x ↦ x ^ 2)
        (Set.univ : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ) × Unit)) 0 1 Nat.one_pos
        (P r) (P (r + 1)) := by
  constructor
  · intro c d hcd
    have hover := overestimatorErr_sq_lt hcd
    have hpos : 0 < (d - c) ^ 2 / 4 := div_pos (sq_pos_of_pos (sub_pos.mpr hcd)) (by norm_num)
    have hmid : |((c + d) / 2) ^ 2 - cellInterpolant (fun x : ℝ ↦ x ^ 2) c d ((c + d) / 2)| =
        (d - c) ^ 2 / 4 := by
      rw [cellInterpolant_sq_lt hcd ((c + d) / 2)]
      have hring : ((c + d) / 2) ^ 2 - ((c + d) * ((c + d) / 2) - c * d) = -((d - c) ^ 2 / 4) := by
        ring
      rw [hring, abs_neg, abs_of_pos hpos]
    exact ⟨hover, hover ▸ hpos, hmid ▸ hpos⟩
  · classical
    let P₀ : IntervalSubdivision 0 2 :=
      ⟨2, by decide, ![0, 1, 2],
        (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all), rfl, rfl⟩
    let Q_seq : ℕ → IntervalSubdivision 0 2 :=
      Nat.rec P₀ (fun _ q ↦ zeroTolStep (by norm_num : (0 : ℝ) < 2) q)
    let P : ℕ → ∀ _ : Fin 1, IntervalSubdivision 0 2 := fun r _ ↦ Q_seq r
    refine ⟨P, fun r ↦ ?_⟩
    let Q := Q_seq r; have hex := exists_nondeg_cell_of_lt (by norm_num : (0 : ℝ) < 2) Q
    let k₀ := Classical.choose hex
    have hspec : Q.pts k₀.castSucc < Q.pts k₀.succ := Classical.choose_spec hex
    let a₀ := Q.pts k₀.castSucc; let b₀ := Q.pts k₀.succ; let m : ℝ := (a₀ + b₀) / 2
    let z0 : Fin Q.n → ℝ := fun j ↦ if j = k₀ then 1 else 0
    let lam0 : Fin (Q.n + 1) → ℝ :=
      fun j ↦ if j = k₀.castSucc then 1 / 2 else if j = k₀.succ then 1 / 2 else 0
    let dpw0 : ℝ := cellInterpolant (fun x : ℝ ↦ x ^ 2) a₀ b₀ m
    have hsat : SatisfiesPwlEnvelopeMILP Q (fun x : ℝ ↦ x ^ 2) z0 lam0 m dpw0 0 := by
      have hadj : ∀ j : Fin (Q.n + 1),
          lam0 j ≤ (if h1 : 0 < j.val then z0 ⟨j.val - 1, by omega⟩ else 0) +
            (if h2 : j.val < Q.n then z0 ⟨j.val, h2⟩ else 0) := by
        intro j
        have hite : ∀ (p : Prop) [Decidable p], (0 : ℝ) ≤ if p then 1 else 0 := fun p _ ↦ by
          split_ifs <;> norm_num
        by_cases hjc : j = k₀.castSucc
        · subst hjc; have hlt : k₀.castSucc.val < Q.n := by simp [Fin.val_castSucc]
          have h0 : 0 ≤ (if h1 : 0 < k₀.castSucc.val then z0 ⟨k₀.castSucc.val - 1, by omega⟩
              else 0) := by split_ifs <;> [exact hite _; exact le_rfl]
          have hval : (⟨k₀.castSucc.val, hlt⟩ : Fin Q.n) = k₀ := Fin.ext (by simp)
          simp only [lam0, ↓reduceIte, hlt, ↓reduceDIte, hval, z0]; linarith
        · by_cases hjs : j = k₀.succ
          · subst hjs; have h1 : 0 < k₀.succ.val := by rw [Fin.val_succ]; omega
            have h0 : 0 ≤ (if h2 : k₀.succ.val < Q.n then z0 ⟨k₀.succ.val, h2⟩ else 0) := by
              split_ifs <;> [exact hite _; exact le_rfl]
            have hval : (⟨k₀.succ.val - 1, by omega⟩ : Fin Q.n) = k₀ := Fin.ext (by simp)
            simp only [lam0, ite_eq_right hjc, ↓reduceIte, h1, ↓reduceDIte, hval, z0]; linarith
          · have hnonneg : 0 ≤ (if h1 : 0 < j.val then z0 ⟨j.val - 1, by omega⟩ else 0) +
                (if h2 : j.val < Q.n then z0 ⟨j.val, h2⟩ else 0) :=
              add_nonneg (by split_ifs <;> [exact hite _; exact le_rfl])
                (by split_ifs <;> [exact hite _; exact le_rfl])
            simpa only [lam0, ite_eq_right hjc, ite_eq_right hjs] using hnonneg
      refine ⟨by simp [z0], fun j ↦ isBinary_ite (j = k₀), ?_,
        fun j ↦ by dsimp only [lam0]; split_ifs <;> norm_num, hadj,
        by rw [sum_midpoint_weights k₀ Q.pts]; dsimp only [m, a₀, b₀]; ring, ?_, ?_, ?_⟩
      · simpa only [mul_one] using (sum_midpoint_weights k₀ (fun _ ↦ (1 : ℝ))).trans (by norm_num)
      · rw [sum_midpoint_weights k₀ (fun j ↦ (Q.pts j) ^ 2), add_zero]
        exact cellInterpolant_of_affineCombo (fun x : ℝ ↦ x ^ 2) (by norm_num)
          (by dsimp only [m, a₀, b₀]; ring)
      · rw [sum_indicator_mul k₀ (fun j ↦ overestimatorErr (fun x ↦ x ^ 2)
          (Q.pts j.castSucc) (Q.pts j.succ)), overestimatorErr_sq_lt hspec]
        linarith [sq_nonneg (b₀ - a₀)]
      · rw [sum_indicator_mul k₀ (fun j ↦ underestimatorErr (fun x ↦ x ^ 2)
          (Q.pts j.castSucc) (Q.pts j.succ)), underestimatorErr_sq_lt hspec]
    have herr_pos : 0 < |m ^ 2 - dpw0| := by
      have hpos : 0 < (b₀ - a₀) ^ 2 / 4 := div_pos (sq_pos_of_pos (sub_pos.mpr hspec)) (by norm_num)
      have hmid : |m ^ 2 - dpw0| = (b₀ - a₀) ^ 2 / 4 := by
        dsimp only [dpw0, m]; rw [cellInterpolant_sq_lt hspec ((a₀ + b₀) / 2)]
        have hring : ((a₀ + b₀) / 2) ^ 2 - ((a₀ + b₀) * ((a₀ + b₀) / 2) - a₀ * b₀) =
            -((b₀ - a₀) ^ 2 / 4) := by ring
        rw [hring, abs_neg, abs_of_pos hpos]
      rwa [hmid]
    exact ⟨(fun _ ↦ m), (fun _ ↦ dpw0), (), (fun _ ↦ z0), (fun _ ↦ lam0), (fun _ ↦ 0),
      (fun _ ↦ k₀), ⟨fun _ ↦ hsat, Set.mem_univ _⟩, fun _ ↦ by simp [z0], ⟨0, herr_pos⟩,
      fun _ ↦ ⟨fun _ ↦ rfl, fun hle ↦ absurd herr_pos (not_lt.mpr hle)⟩⟩

end Witnesses

end Optimization
