@[expose] public section

namespace Papers.arxiv_2506_15336

open Polynomial Complex Matrix.SpecialLinearGroup

open scoped MatrixGroups Polynomial

theorem isCReversible_def {n : ℕ} (g : SL(n, ℂ)) :
    IsCReversible g ↔ ∃ h : SL(n, ℂ), h * g * h⁻¹ = (map (starRingEnd ℂ) g)⁻¹ :=
  Iff.rfl

end Papers.arxiv_2506_15336
end
