@[expose] public section

open scoped Matrix ComplexOrder

namespace ProbabilityTheory

section ComplexGramDefs

variable {ι κ : Type*} [Fintype ι]

lemma complexGramMatrix_isHermitian (A : Matrix ι κ ℂ) :
    (complexGramMatrix A).IsHermitian := by
  rw [Matrix.IsHermitian, complexGramMatrix_def, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

end ComplexGramDefs
end ProbabilityTheory
end
