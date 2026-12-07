@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra

open Filter Topology CStarModule

namespace Papers.arxiv_2312_17618

section CompleteModuleTheory

variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]

lemma repeatBasisFirstN_def {E : Type*} (e : ℕ → E) (n k : ℕ) :
    repeatBasisFirstN e n k = if k < n then e k else e (k - n) := rfl

end CompleteModuleTheory
end Papers.arxiv_2312_17618
end
