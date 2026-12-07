public section

namespace LeftBrace

section SqDoubleCycleSet

@[simp, grind =]
lemma sqDoubleSigma_apply {G : Type*} [LeftBrace G] (a u b v : G) :
    sqDoubleSigma (a, u) (b, v) = (LeftBrace.lambda a⁻¹ b, a⁻¹ * v) := by rfl

end SqDoubleCycleSet
end LeftBrace
end
