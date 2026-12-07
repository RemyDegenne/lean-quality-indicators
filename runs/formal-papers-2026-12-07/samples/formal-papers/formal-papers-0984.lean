public section

namespace Papers.arxiv_2608_14059

open scoped ENNReal LinearAlgebra.Projectivization

section AffineAndLinePts

variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

theorem card_affineChartDirections :
    (affineChartDirections n 𝔽).card = Fintype.card 𝔽 ^ (2 * n) - 1 := by
  classical
  have h0 : Fintype.card {x : HorizontalSpace n 𝔽 // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  rw [← Fintype.card_coe, ← Fintype.card_congr (affineChartEquiv n 𝔽),
    Fintype.card_subtype_compl, h0, card_horizontalSpace]

end AffineAndLinePts
end Papers.arxiv_2608_14059
end
