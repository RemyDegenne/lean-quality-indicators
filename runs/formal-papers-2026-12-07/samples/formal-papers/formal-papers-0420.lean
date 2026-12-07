public section

namespace Papers.arxiv_2103_16503

open scoped BigOperators

theorem sicInterferenceFactor_conventionalDecodingOrder_eq (α : Fin 3 → ℝ) (ζ : ℝ)
    (n m₁ m₂ : Fin 3) :
    sicInterferenceFactor conventionalDecodingOrder α ζ n m₁ =
      sicInterferenceFactor conventionalDecodingOrder α ζ n m₂ :=
  sicInterferenceFactor_eq_of_decodedBefore_eq (decodedBefore_conventionalDecodingOrder_eq m₁ m₂ n)

end Papers.arxiv_2103_16503
end
