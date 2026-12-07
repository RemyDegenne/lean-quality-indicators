namespace Papers.arxiv_2408_14098

open CategoryTheory CategoryTheory.Extriangulated CategoryTheory.Limits Preadditive Opposite

open TauCeti ZeroObject

universe w v u

public section

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]

theorem rightAdmissibleSubcat_injectiveSubcat_iff (S : ExtriangulatedStructure.{w} C)
    (X : ObjectProperty C) (A : C) :
    rightAdmissibleSubcat S (injectiveSubcat S) X A ↔
      ∃ (X₁ X₀ : C) (a : X₁ ⟶ X₀) (b : X₀ ⟶ A) (δ : S.EObj A X₁),
        X X₁ ∧ X X₀ ∧ IsCoexactOn S (injectiveSubcat S) a b δ := by
  constructor
  · rintro ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco, _⟩
    exact ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco⟩
  · rintro ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco⟩
    exact ⟨X₁, X₀, a, b, δ, hX₁, hX₀, hco, isExactOn_injectiveSubcat hco.isETriangle⟩

end
end Papers.arxiv_2408_14098
