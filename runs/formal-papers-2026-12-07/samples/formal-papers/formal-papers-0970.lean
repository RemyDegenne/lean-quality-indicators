public section

noncomputable section

namespace Papers.arxiv_2201_04521

open Filter MeasureTheory Metric NumericalAnalysis Set Topology

open scoped NNReal

section Stage2YellowSolver

theorem contractingWith_stage2YellowSliceOp {S : TrafficSignal} (G : SLGrid S) {tY dtSlice t : ℝ}
    (hdt : 0 < dtSlice) (hdt_le : dtSlice ≤ G.dt) (ht : t + dtSlice ≤ tR S tY)
    {UR_int : StateVec → ℝ} (hm : ∃ m, ∀ x, m ≤ UR_int x) (U_next : SliceGrid G) :
    ContractingWith (yellowSliceContractConst G tY dtSlice t)
      (stage2YellowSliceOp G tY dtSlice t UR_int U_next) := by
  obtain ⟨m, hm⟩ := hm
  have ht_lt : t < tR S tY := by linarith
  have ht_le : t ≤ tR S tY := ht_lt.le
  refine ⟨yellowSliceContractConst_lt_one G hdt ht_lt, ?_⟩
  rw [lipschitzWith_iff_dist_le_mul]
  intro U V
  refine (dist_sliceGrid_le_iff G
    (mul_nonneg (yellowSliceContractConst G tY dtSlice t).2 dist_nonneg)).mpr fun ⟨i, j⟩ ↦ ?_
  rw [stage2YellowSliceOp_def, stage2YellowSliceOp_def]
  by_cases hi0 : i.val = 0
  · simp only [hi0, ↓reduceIte, sub_self, abs_zero]
    exact mul_nonneg (yellowSliceContractConst G tY dtSlice t).2 dist_nonneg
  · by_cases hd : dBeta S tY (G.gridVel j.val) t ≤ G.gridPos i.val
    · simp only [hi0, ↓reduceIte, hd, sub_self, abs_zero]
      exact mul_nonneg (yellowSliceContractConst G tY dtSlice t).2 dist_nonneg
    · have hd_lt : G.gridPos i.val < dBeta S tY (G.gridVel j.val) t := not_le.mp hd
      simp only [hi0, ↓reduceIte, hd]
      let τ := adaptiveYellowStep S tY dtSlice t (G.gridState i.val j.val)
      have hd_st : dCoord (G.gridState i.val j.val) <
          dBeta S tY (vCoord (G.gridState i.val j.val)) t := by
        rwa [dCoord_gridState, vCoord_gridState]
      have hmin_eq : min dtSlice (tR S tY - t) = dtSlice := min_eq_left (by linarith)
      have hτ_Ioc : τ ∈ Set.Ioc 0 dtSlice :=
        hmin_eq ▸ adaptiveYellowStep_mem_Ioc hdt ht_lt hd_st
      have hbddU := bddBelow_yellowSlice G tY dtSlice t hdt hdt_le ht hm U_next U hi0 hd_lt
      have hbddV := bddBelow_yellowSlice G tY dtSlice t hdt hdt_le ht hm U_next V hi0 hd_lt
      have hsub := abs_slNodeUpdate_sub_le_of_bddBelow G τ hbddU hbddV
        (C := (1 - τ / dtSlice) * dist U V) fun a ha ↦ ?_
      · have hκ_le : 1 - τ / dtSlice ≤ (yellowSliceContractConst G tY dtSlice t : ℝ) := by
          have hle : Real.toNNReal
              (if i.val ≠ 0 ∧ G.gridPos i.val < dBeta S tY (G.gridVel j.val) t then
                1 - τ / dtSlice else 0) ≤ yellowSliceContractConst G tY dtSlice t := by
            rw [yellowSliceContractConst]
            exact Finset.le_sup (f := fun p : Fin (G.Nd + 1) × Fin (G.Nv + 1) ↦
              Real.toNNReal
                (if p.1.val ≠ 0 ∧ G.gridPos p.1.val < dBeta S tY (G.gridVel p.2.val) t then
                  1 - adaptiveYellowStep S tY dtSlice t (G.gridState p.1.val p.2.val) / dtSlice
                else 0))
              (Finset.mem_univ (i, j))
          have hle_r : ((Real.toNNReal
              (if i.val ≠ 0 ∧ G.gridPos i.val < dBeta S tY (G.gridVel j.val) t then
                1 - τ / dtSlice else 0) : ℝ≥0) : ℝ) ≤
              (yellowSliceContractConst G tY dtSlice t : ℝ) := by exact_mod_cast hle
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi0, hd_lt⟩ h] at hle_r
          rwa [Real.coe_toNNReal _ (sub_nonneg.mpr ((div_le_one hdt).mpr hτ_Ioc.2))] at hle_r
        exact hsub.trans (mul_le_mul_of_nonneg_right hκ_le dist_nonneg)
      · obtain ⟨_, _, hfd, hfv, hft, _, _, _⟩ := foot_mem_yellow G hdt hdt_le ht hi0 hd_lt ha
        let bCurr : ℝ → ℝ := fun v ↦ yellowBoundaryFormula S tY UR_int v t
        have hU := abs_gridYellowCutInterp_sub_le G (b₁ := bCurr) (b₂ := bCurr) (C := dist U V)
          ht_le hfd hfv hft
          (fun i' hi' j' hj' _ ↦
            (dist_sliceGrid_le_iff_toGridFun G (U := U) (V := V)
              dist_nonneg).mp le_rfl i' hi' j' hj')
          (fun v _ ↦ by rw [sub_self, abs_zero]; exact dist_nonneg)
        let nextEval : StateVec → ℝ := fun z ↦
          gridYellowCutInterp G tY (t + dtSlice) (toGridFun G U_next)
            (fun v ↦ yellowBoundaryFormula S tY UR_int v (t + dtSlice))
            (stateVec (min (dCoord z) (dBeta S tY (vCoord z) (t + dtSlice))) (vCoord z))
        have hN : |nextEval (slFoot (G.gridState i.val j.val) a τ) -
            nextEval (slFoot (G.gridState i.val j.val) a τ)| ≤ 0 := by
          rw [sub_self, abs_zero]
        have hEval := abs_spaceTimeCutCellEval_sub_le_weighted hdt ⟨hτ_Ioc.1.le, hτ_Ioc.2⟩
          (slFoot (G.gridState i.val j.val) a τ) hU hN
        rw [mul_zero, add_zero] at hEval
        exact hEval

end Stage2YellowSolver
end Papers.arxiv_2201_04521
end
end
