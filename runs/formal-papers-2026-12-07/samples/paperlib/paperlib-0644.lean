public section

noncomputable section

namespace Sobolev

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace Topology

open scoped Distributions ENNReal NNReal

section ScaledGradient

theorem exists_wholeSpace_trudingerMoser_const_of_grad_le {R M α : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hα0 : 0 ≤ α) (hα : α * R ^ 2 < 4 * Real.pi) :
    ∃ C > 0, ∀ u : W1p (volume : Measure (EuclideanSpace ℝ (Fin 2))) ⊤ 2,
      ‖W1p.gradient u‖ ≤ R → ‖W1p.value u‖ ≤ M →
      Integrable (fun x ↦ Real.exp (α * (W1p.value u x) ^ 2) - 1) volume ∧
        ∫ x, (Real.exp (α * (W1p.value u x) ^ 2) - 1) ≤ C := by
  have hC_pos : 0 < wholeSpaceTMConst (α * R ^ 2) / R ^ 2 * M ^ 2 :=
    mul_pos (div_pos (wholeSpaceTMConst_pos (mul_nonneg hα0 (sq_nonneg R)) hα) (sq_pos_of_pos hR))
      (sq_pos_of_pos hM)
  refine ⟨wholeSpaceTMConst (α * R ^ 2) / R ^ 2 * M ^ 2, hC_pos, fun u hgrad hval ↦
    ⟨integrable_exp_mul_sq_sub_one u hα0, ?_⟩⟩
  have hsq : ‖W1p.value u‖ ^ 2 ≤ M ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (W1p.value u)]) hval
  exact (integral_exp_mul_sq_sub_one_le_of_grad_le hR hα0 hα u hgrad).trans
    (mul_le_mul_of_nonneg_left hsq
      (div_nonneg (wholeSpaceTMConst_pos (mul_nonneg hα0 (sq_nonneg R)) hα).le (sq_nonneg R)))

end ScaledGradient
end Sobolev
end
end
