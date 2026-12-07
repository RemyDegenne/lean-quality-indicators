public section

namespace Papers.arxiv_2101_08529

open MeasureTheory Real Set Filter Topology

open scoped BigOperators ComplexConjugate ComplexOrder ENNReal Matrix

theorem gvmExponent_gvmDelta_sub {k : ℕ} (hk : 1 ≤ k) (μ κ : Fin k → ℝ) (θ : ℝ) :
    gvmExponent (gvmDelta μ) κ (θ - μ ⟨0, by omega⟩) =
      ∑ j : Fin k, κ j * Real.cos (((j.1 : ℝ) + 1) * (θ - μ j)) := by
  rw [gvmExponent_def]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  by_cases hj : j.1 = 0
  · have hjeq : (⟨0, by omega⟩ : Fin k) = j := Fin.ext hj.symm
    simp only [hj, ↓reduceDIte, add_zero, hjeq]
  · simp only [hj, ↓reduceDIte]
    have hj1 : ((⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 : ℝ) + 2 = (j.1 : ℝ) + 1 := by
      have hpos : 1 ≤ j.1 := Nat.pos_of_ne_zero hj
      have hcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by
        simpa using Nat.cast_sub hpos (R := ℝ)
      simp only [hcast]
      ring
    have hidx : (⟨(⟨j.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, by omega⟩ : Fin k) = j :=
      Fin.ext (by dsimp; omega)
    rw [← hj1, cos_mul_add_gvmDelta, hidx]
    congr 1
    ring

end Papers.arxiv_2101_08529
end
