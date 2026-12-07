@[expose] public section

namespace Papers.arxiv_2109_04291

open CategoryTheory Order Function Set

universe u

theorem funcImageFactorizationIso_unique {𝒜 ℐ ℬ : Type u ⥤ SupLat.{u}}
    {q : 𝒜 ⟶ ℐ} {i : ℐ ⟶ ℬ} {f : 𝒜 ⟶ ℬ} (h : IsFuncImageFactorization q i f)
    {iso₁ iso₂ : ℐ ≅ funcImage f}
    (h₁ : q ≫ iso₁.hom = funcFactorSurj f) (h₂ : q ≫ iso₂.hom = funcFactorSurj f) :
    iso₁ = iso₂ := by
  have : Epi q := (isFuncSurjection_iff_epi q).mp h.1
  exact Iso.ext ((cancel_epi q).mp (h₁.trans h₂.symm))

end Papers.arxiv_2109_04291
end
