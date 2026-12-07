@[expose] public section

open ContinuousLinearMap (proj comp_apply proj_apply)

open scoped ContDiff

namespace Papers.arxiv_2110_06849

open Manifold

section InvariantVariables

section SimMapSimp

variable (p : Fin 3 → ℝ) (q : Fin 2 → ℝ)

@[simp] theorem secMap5_apply : secMap5 q = ![q 0, q 1, 0] := by
  ext j; fin_cases j <;> simp [secMap5]

end SimMapSimp
end InvariantVariables
end Papers.arxiv_2110_06849
end
