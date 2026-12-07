public section

namespace Papers.arxiv_2503_23651

open PreAbstractSimplicialComplex AbstractSimplicialComplex

namespace EdgeLoop

variable {ι : Type*} [DecidableEq ι] {X : AbstractSimplicialComplex ι} {x₀ : ι} {m : ℕ}

@[simp]
theorem const_repeatVertex (X : AbstractSimplicialComplex ι) (x₀ : ι) (m : ℕ)
    (i : Fin (m + 1)) :
    (const X x₀ m).repeatVertex i = const X x₀ (m + 1) := by
  ext k; simp

end EdgeLoop
end Papers.arxiv_2503_23651
end
