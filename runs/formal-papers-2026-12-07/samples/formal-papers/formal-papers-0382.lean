@[expose] public section

namespace Papers.arxiv_2207_09617

open scoped Matrix RealInnerProductSpace

theorem tensorInner_add_right (A B C : Tensor3) :
    tensorInner A (B + C) = tensorInner A B + tensorInner A C := by
  simp [tensorInner, Matrix.transpose_add, mul_add, Matrix.trace_add]

end Papers.arxiv_2207_09617
end
