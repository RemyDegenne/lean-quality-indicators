@[expose] public section

open scoped Matrix

namespace ProbabilityTheory

section GramMatrixDefs

variable {ι κ : Type*} [Fintype ι]

@[simp, grind =]
lemma gramMatrix_apply (X : Matrix ι κ ℝ) (j k : κ) :
    gramMatrix X j k = ∑ i : ι, X i j * X i k := by
  simp [gramMatrix_def, Matrix.mul_apply]

end GramMatrixDefs
end ProbabilityTheory
end
