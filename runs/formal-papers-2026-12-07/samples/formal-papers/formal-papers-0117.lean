public section

noncomputable section

namespace Papers.arxiv_2211_08120

open Convexity MeasureTheory ProbabilityTheory Matrix

open scoped Matrix NNReal

section ClassicalScatter

variable {g p : ℕ} {n : Fin g → ℕ}

theorem posSemidef_classicalBetweenScatter (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    (classicalBetweenScatter x).PosSemidef := by
  rw [classicalBetweenScatter_def]
  exact (posSemidef_sum _ fun j _ ↦ (posSemidef_vecMulVec_self _).smul
    (Nat.cast_nonneg (n j))).smul (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _))

end ClassicalScatter
end Papers.arxiv_2211_08120
end
end
