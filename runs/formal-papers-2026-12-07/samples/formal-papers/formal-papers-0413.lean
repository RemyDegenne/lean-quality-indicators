public section

open Filter Function

open scoped ENNReal Topology

namespace Papers.arxiv_2203_10394

section PetersAlgebraicEntropy

namespace ZeroMemFinset

variable {G : Type*} [AddCommGroup G]

@[simp, grind =] theorem le_iff {E F : ZeroMemFinset G} :
    E ≤ F ↔ F.toFinset ⊆ E.toFinset := Iff.rfl

end ZeroMemFinset
end PetersAlgebraicEntropy
end Papers.arxiv_2203_10394
end
