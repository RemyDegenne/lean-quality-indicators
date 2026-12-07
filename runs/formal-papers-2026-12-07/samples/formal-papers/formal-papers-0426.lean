@[expose] public section

open scoped FinsetFamily

namespace Papers.arxiv_2412_11901

open Finset

section ExactOneClaim

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem linearIndependent_exactOneClaimMvPoly {d : ℕ} {ℱ : Finset (Finset α)}
    {B : Finset α → Finset α} {Y Z : Finset α} (hℱ : (ℱ : Set (Finset α)).Sized (d + 1))
    (hB : ∀ F ∈ ℱ, ℱ.HasForbiddenSubset F (B F)) (hY_notMem : Y ∉ ℱ) (hY_card : #Y = d + 1)
    (hZY : Z ⊂ Y) (hm₀ : #{F ∈ ℱ | F ∩ Y = Z ∧ B F = Z} ≠ 1) :
    LinearIndependent ℝ (exactOneClaimMvPoly d ℱ B Y Z) :=
  LinearIndependent.of_comp (evalCharVecLinearMap ℝ α)
    (linearIndependent_evalCharVecLinearMap_exactOneClaimMvPoly hℱ hB hY_notMem hY_card hZY hm₀)

end ExactOneClaim
end Papers.arxiv_2412_11901
end
