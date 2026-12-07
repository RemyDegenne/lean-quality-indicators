public section

namespace NeuralNetwork

open scoped InnerProductSpace Matrix

section ShearTopology

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]

@[simp, grind =] lemma sympLowHomeomorph_apply {g : E → E} (hg : Continuous g) (z : E × E) :
    sympLowHomeomorph hg z = sympLow g z := by rfl

end ShearTopology
end NeuralNetwork
end
