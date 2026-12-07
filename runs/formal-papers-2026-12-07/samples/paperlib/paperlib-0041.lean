public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace intervalIntegral

open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace OneDimensionalSobolev

section AffineScaling

theorem memLp_comp_affine {mu : Measure ℝ} [mu.IsAddHaarMeasure]
    {Omega Omega' : Opens ℝ} {s : ℝ} (hs : s ≠ 0) (c : ℝ)
    (hmaps : MapsTo (fun x : ℝ ↦ s * x + c) Omega' Omega) {g : ℝ → ℝ} {p : ℝ≥0∞}
    (hg : MemLp g p (mu.restrict Omega)) :
    MemLp (fun x ↦ g (s * x + c)) p (mu.restrict Omega') :=
  (eLpNorm_comp_affine_le hs c hmaps g p).trans_lt <|
    ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      hg.eLpNorm_lt_top

end AffineScaling
end OneDimensionalSobolev
end
end
