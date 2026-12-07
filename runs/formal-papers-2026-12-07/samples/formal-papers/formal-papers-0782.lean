public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Filter Matrix MeasureTheory Metric Set Topology

open scoped Asymptotics BigOperators Real SchwartzMap

section KernelParameters

theorem delta_kernelS2 : kernelS2.δ = 2 := by
  refine delta_eq_of_apply_single kernelS2 (by simp) ?_
  have hx0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by simp
  have hxn : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ = 1 := by simp
  rw [kernelS2_apply, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, PiLp.smul_apply,
    smul_eq_mul, hx0, hxn]
  norm_num

end KernelParameters
end Papers.arxiv_2208_09753
end
end
