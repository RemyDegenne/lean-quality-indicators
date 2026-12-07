public section

namespace Papers.arxiv_1709_07620

open Filter MeasureTheory Set

theorem hasDerivAt_pwlcmStep_right {p y : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hy : p < y) :
    HasDerivAt (pwlcmStep p) (-1 / (1 - p)) y ∧ (-1 / (1 - p) : ℝ) < -1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hEq : pwlcmStep p =ᶠ[nhds y] fun t ↦ (1 - t) / (1 - p) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    unfold pwlcmStep
    simp only [not_le.mpr ht, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · have hderiv : HasDerivAt (fun t : ℝ ↦ (1 - t) / (1 - p)) (-1 / (1 - p)) y := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub (1 : ℝ)
      simpa using hsub.div_const (1 - p)
    exact hderiv.congr_of_eventuallyEq hEq
  · rw [div_lt_iff₀ h1p]
    linarith [hp.1]

end Papers.arxiv_1709_07620
end
