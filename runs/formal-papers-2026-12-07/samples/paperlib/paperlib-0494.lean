public section

namespace PaperLib

open Filter _root_.MeasureTheory Metric _root_.NormedSpace Set Topology

open scoped ENNReal NNReal

namespace ContinuousLinearMap

section Domination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]

theorem isWeaklyDemiDunfordPettis_of_nonneg_le_id {S T : E →L[ℝ] E}
    (hS : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ S x)
    (hST : ∀ ⦃x : E⦄, 0 ≤ x → S x ≤ T x)
    (hTid : ∀ ⦃x : E⦄, 0 ≤ x → T x ≤ x)
    (hTwddp : IsWeaklyDemiDunfordPettis T) :
    IsWeaklyDemiDunfordPettis S := by
  refine isWeaklyDemiDunfordPettis_iff.2 fun x f hx hf hdiff ↦ ?_
  let PT : E →ₗ[ℝ] E := LinearMap.id - (T : E →ₗ[ℝ] E)
  let PS : E →ₗ[ℝ] E := LinearMap.id - (S : E →ₗ[ℝ] E)
  have hPT_pos : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ PT u := fun u hu ↦ sub_nonneg.mpr (hTid hu)
  have hPT_le : ∀ ⦃u : E⦄, 0 ≤ u → PT u ≤ u := fun u hu ↦
    sub_le_self u ((hS hu).trans (hST hu))
  have hPS_pos : ∀ ⦃u : E⦄, 0 ≤ u → 0 ≤ PS u := fun u hu ↦
    sub_nonneg.mpr ((hST hu).trans (hTid hu))
  have hPS_le : ∀ ⦃u : E⦄, 0 ≤ u → PS u ≤ u := fun u hu ↦ sub_le_self u (hS hu)
  have hnorm_le : ∀ n : ℕ, ‖x n - T (x n)‖ ≤ ‖x n - S (x n)‖ := by
    intro n
    have habs_le : |x n - T (x n)| ≤ |x n - S (x n)| := by
      change |PT (x n)| ≤ |PS (x n)|
      rw [abs_map_eq_map_abs_of_nonneg_le_id PT hPT_pos hPT_le (x n),
        abs_map_eq_map_abs_of_nonneg_le_id PS hPS_pos hPS_le (x n)]
      change |x n| - T |x n| ≤ |x n| - S |x n|
      exact sub_le_sub_left (hST (abs_nonneg (x n))) |x n|
    simpa only [norm_abs_eq_norm] using norm_le_norm_of_nonneg_of_le (abs_nonneg _) habs_le
  have hTdiff : Tendsto (fun n ↦ x n - T (x n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_le (tendsto_zero_iff_norm_tendsto_zero.1 hdiff))
  exact isWeaklyDemiDunfordPettis_iff.1 hTwddp hx hf hTdiff

end Domination
end ContinuousLinearMap
end PaperLib
end
