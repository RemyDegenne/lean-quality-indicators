public section

open Filter MeasureTheory

open scoped Matrix Topology

namespace Papers.arxiv_2310_19219

section FirstPassageAndGreen

variable {K : Type*} [Fintype K]

theorem applyGenerator_meanFirstPassageTime_eq_greenDirac_sub [Nonempty K] [DecidableEq K]
    {k : K → K → ℝ} (hk : IsIrreducibleJumpRates k) (z x : K) :
    applyGenerator k (fun u ↦ meanFirstPassageTime k u z) x =
      greenDirac k z x - stationaryMean k (greenDirac k z) := by
  rw [stationaryMean_greenDirac hk z]
  by_cases hxz : x = z
  · subst hxz
    rw [applyGenerator_apply, greenDirac_self]
    have hdiag : ∑ y : K, k x y * (meanFirstPassageTime k y x - meanFirstPassageTime k x x) =
        ∑ y : K, k x y * meanFirstPassageTime k y x :=
      Finset.sum_congr rfl fun y _ ↦ by rw [meanFirstPassageTime_self, sub_zero]
    rw [hdiag]
    have hret := stationaryDist_mul_sum_rate_meanFirstPassageTime hk x
    have hpos : stationaryDist k x ≠ 0 := stationaryDist_ne_zero hk x
    apply mul_left_cancel₀ hpos
    rw [hret]; field_simp [hpos]
  · rw [greenDirac_of_ne k hxz]
    linarith [applyGenerator_meanFirstPassageTime_add_one_of_ne hk hxz]

end FirstPassageAndGreen
end Papers.arxiv_2310_19219
end
