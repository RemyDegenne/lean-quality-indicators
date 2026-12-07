public section

open Filter MeasureTheory Set

open scoped Topology Interval

namespace Papers.arxiv_2609_29898

namespace Complex

open _root_.Complex

@[simp, grind =]
theorem upperIncompleteGamma_zero_right {s : ℂ} (hs : 0 < s.re) :
    upperIncompleteGamma s 0 = Complex.Gamma s := by
  have h := partialGamma_add_upperIncompleteGamma hs le_rfl
  rw [Complex.partialGamma, intervalIntegral.integral_same, zero_add] at h
  exact h

end Complex
end Papers.arxiv_2609_29898
end
