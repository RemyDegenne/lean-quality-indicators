@[expose] public section

namespace Matrix

section Witnesses

open scoped PowerSeries

theorem quotientDerivMatrix_real_witness :
    let g : ℝ → ℝ := fun t ↦ t ^ 2
    let h : ℝ → ℝ := fun t ↦ t + 1
    (quotientDerivMatrix g h 0 2).det = 2 ∧
      iteratedDeriv 2 (fun t : ℝ ↦ g t / h t) 0 = 2 := by
  intro g h
  have hg : ContDiffAt ℝ 2 g 0 := by unfold g; fun_prop
  have hh : ContDiffAt ℝ 2 h 0 := by unfold h; fun_prop
  have hv : h 0 ≠ 0 := by simp [h]
  have hdiv := iteratedDeriv_div_eq_det_quotientDerivMatrix hg hh hv
  have hg0 : iteratedDeriv 0 g 0 = 0 := by simp [g]
  have hg1 : iteratedDeriv 1 g 0 = 0 := by simp [g]
  have hg2 : iteratedDeriv 2 g 0 = 2 := by simp [g]
  have hh0 : iteratedDeriv 0 h 0 = 1 := by simp [h]
  have hh1 : iteratedDeriv 1 h 0 = 1 := by
    change iteratedDeriv 1 (fun t : ℝ ↦ (fun z : ℝ ↦ z) (t + 1)) 0 = 1
    rw [iteratedDeriv_comp_add_const 1 (fun z : ℝ ↦ z) 1]
    simp [iteratedDeriv_fun_id]
  have hh2 : iteratedDeriv 2 h 0 = 0 := by
    change iteratedDeriv 2 (fun t : ℝ ↦ (fun z : ℝ ↦ z) (t + 1)) 0 = 0
    rw [iteratedDeriv_comp_add_const 2 (fun z : ℝ ↦ z) 1]
    simp [iteratedDeriv_fun_id]
  have hdet : (quotientDerivMatrix g h 0 2).det = 2 := by
    rw [det_fin_three]
    simp [quotientDerivMatrix_apply, hg0, hg1, hg2, hh0, hh1, hh2]
  refine ⟨hdet, ?_⟩
  rw [hdiv, hdet]
  simp [h]

end Witnesses
end Matrix
end
