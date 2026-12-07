@[expose] public section

namespace FiniteElement.AnisotropicLagrange

open MeasureTheory Set

open scoped ContDiff

section ApelError2D

theorem apelL2Const_pos (k : ℕ) : 0 < apelL2Const k := by
  rw [apelL2Const_def]; have h1 := lagrangeL2Const1D_pos k; exact lt_max_of_lt_left (by positivity)

end ApelError2D
end FiniteElement.AnisotropicLagrange
end
