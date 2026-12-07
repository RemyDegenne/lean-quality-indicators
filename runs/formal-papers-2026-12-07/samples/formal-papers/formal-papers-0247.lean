public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

theorem cbModeIso_ext_points {t₁ t₂ : DyadicTriangle}
    {φ₁ φ₂ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)}
    (hpts : ∀ i : Fin 3,
      φ₁ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩ =
        φ₂ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩) :
    φ₁ = φ₂ := by
  obtain ⟨σ₁, hσ₁, _⟩ := cbModeIso_perm_points φ₁
  obtain ⟨Φℝ, hΦℝ⟩ := realAffineEquiv_of_dyadicTriangles t₁ t₂ σ₁
  have hσ₂ : ∀ i : Fin 3,
      (φ₂ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩).1 = t₂.points (σ₁ i) := by
    intro i
    rw [← congrArg Subtype.val (hpts i), hσ₁ i]
  have h1 := cbModeIso_eq_realAffine φ₁ hσ₁ hΦℝ
  have h2 := cbModeIso_eq_realAffine φ₂ hσ₂ hΦℝ
  exact DFunLike.ext φ₁ φ₂ fun x ↦ Subtype.ext (toRealVec_injective ((h1 x).trans (h2 x).symm))

end Papers.arxiv_2510_07244
end
