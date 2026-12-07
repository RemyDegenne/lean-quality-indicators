public section

namespace Combinatorics

namespace AztecPyramidPartition

@[simp, grind =]
theorem simplexEquiv_apply_fst (k : ℕ) (P : AztecPyramidPartition k) :
    (simplexEquiv k P).1.1 = P.evenRemoved.map (aztecEvenSimplexEquiv k).toEmbedding := by rfl

end AztecPyramidPartition
end Combinatorics
end
