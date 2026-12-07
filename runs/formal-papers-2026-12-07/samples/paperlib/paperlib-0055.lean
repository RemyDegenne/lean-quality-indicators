public section

open Bornology Filter Set Topology

open scoped InnerProductSpace NNReal

namespace PaperLib.MonotoneOperator

open _root_.MonotoneOperator

section GramContraction

section HilbertGram

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

theorem norm_one_sub_smul_comp_adjoint_le_one_of_mem_Icc (C : H₁ →L[ℝ] H₂) {α : ℝ}
    (hα : α ∈ Set.Icc 0 (2 / ‖C‖ ^ 2)) :
    ‖(1 : H₂ →L[ℝ] H₂) - α • (C.comp C.adjoint)‖ ≤ 1 := by
  refine norm_one_sub_smul_comp_adjoint_le_one C hα.1 ?_
  by_cases hC0 : C = 0
  · simp [hC0]
  · have hCpos : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC0)
    exact (le_div_iff₀ hCpos).mp hα.2

end HilbertGram
end GramContraction
end PaperLib.MonotoneOperator
end
