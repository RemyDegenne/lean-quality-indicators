public section

noncomputable section

open Convex MeasureTheory ProbabilityTheory Set

open PaperLib.Convex (IsUnconditional)

open scoped ENNReal

namespace Papers.arxiv_0803_0433

theorem covariance_comp_coord_nonneg_of_isUnconditional {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSymmetricConvexBody K)
    (hunc : IsUnconditional K) {i j : Fin n} (hij : i ≠ j) {f g : ℝ → ℝ}
    (hf_even : Function.Even f) (hg_even : Function.Even g)
    (hf_mono : MonotoneOn f (Set.Ici 0)) (hg_mono : MonotoneOn g (Set.Ici 0))
    (hmass : ∀ ⦃y yb z zb : ℝ⦄, 0 < yb → yb < y → 0 < zb → zb < z →
      crossSectionMass K i j y zb * crossSectionMass K i j yb z ≤
        crossSectionMass K i j y z * crossSectionMass K i j yb zb) :
    0 ≤ ProbabilityTheory.covariance (fun x ↦ f (x i)) (fun x ↦ g (x j))
      (uniformBodyMeasure K) := by
  rw [covariance_comp_coord_eq_sixteen_div_volume_sq_mul_integral_pos hK hunc hij hf_even hg_even
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded i
      hf_even hf_mono)
    (memLp_two_comp_coord_of_even_monotoneOn hK.isClosed.measurableSet hK.isBounded j
      hg_even hg_mono)]
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_posConeFourCoords fun _ hp ↦
      covIntegrand_nonneg_on_posCone hf_mono hg_mono hmass hp)

end Papers.arxiv_0803_0433
end
end
