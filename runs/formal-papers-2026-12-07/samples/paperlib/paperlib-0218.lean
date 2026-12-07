@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology

open scoped ENNReal NNReal BigOperators

namespace ProbabilityTheory

section ShiftedDyadicCells

lemma bdgAvgCell_pairwiseDisjoint {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Pairwise (Function.onFun Disjoint fun p : Fin (n + 1) × Fin (bdgSpaceCount n) ↦
      bdgAvgCell T n p.1 p.2) := by
  intro p q hpq
  have hdt : 0 < bdgDt T n := div_pos hT (by positivity)
  have hdx : 0 < bdgDx n := by dsimp only [bdgDx]; positivity
  rw [Function.onFun, Set.disjoint_left]
  intro z hp hq
  apply hpq; refine Prod.ext ?_ ?_
  · apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : bdgTPt T n (p.1.1 + 1) ≤ bdgTPt T n q.1.1 := by
        dsimp only [bdgTPt]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)) hdt.le
      linarith [hp.1.2, hq.1.1]
    · have hle : bdgTPt T n (q.1.1 + 1) ≤ bdgTPt T n p.1.1 := by
        dsimp only [bdgTPt]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)) hdt.le
      linarith [hq.1.2, hp.1.1]
  · apply Fin.ext; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : bdgXPt n (p.2.1 + 1) ≤ bdgXPt n q.2.1 := by
        dsimp only [bdgXPt]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hlt)) hdx.le
        linarith
      linarith [hp.2.2, hq.2.1]
    · have hle : bdgXPt n (q.2.1 + 1) ≤ bdgXPt n p.2.1 := by
        dsimp only [bdgXPt]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr (Nat.succ_le_of_lt hgt)) hdx.le
        linarith
      linarith [hq.2.2, hp.2.1]

end ShiftedDyadicCells
end ProbabilityTheory
end
