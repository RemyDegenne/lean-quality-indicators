public section

namespace Papers.arxiv_2505_06201

section CommonZeroSet

theorem not_isQConjugate_fst_of_isEssentialCommonZeroSet
    {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {q : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} {VcHat : Set (E × E)}
    (hHat : IsEssentialCommonZeroSet q μ₁ μ₂ C VcHat)
    {p₁ p₂ : E × E} (hp₁ : p₁ ∈ VcHat) (hp₂ : p₂ ∈ VcHat) :
    ¬ IsQConjugate q p₁.1 p₂.1 :=
  hHat.2.2.2 p₁ hp₁ p₂ hp₂

end CommonZeroSet
end Papers.arxiv_2505_06201
end
