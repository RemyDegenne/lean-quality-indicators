public section

open Matrix

open scoped BigOperators Pointwise

namespace Papers.arxiv_2506_23131

section Functionals

variable {V : Type*} [Fintype V]

@[simp] theorem weightedMedianDev_add_const (W : Matrix V V ℝ) (x : V → ℝ) (d : ℝ) :
    weightedMedianDev W (fun i ↦ x i + d) = weightedMedianDev W x := by
  rw [weightedMedianDev_def, weightedMedianDev_def]; congr 1; ext y
  refine ⟨fun ⟨c, _, hy⟩ ↦ ⟨c - d, trivial, ?_⟩, fun ⟨c, _, hy⟩ ↦ ⟨c + d, trivial, ?_⟩⟩
  · simpa only [sub_sub_eq_add_sub] using hy
  · simpa only [add_sub_add_right_eq_sub] using hy

end Functionals
end Papers.arxiv_2506_23131
end
