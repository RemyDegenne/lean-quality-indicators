@[expose] public section

open PaperLib

namespace Metric

section IsometryInvariance

theorem _root_.Isometry.hasMetricMagAt_map {M N : Type*} [PseudoMetricSpace M]
    [PseudoMetricSpace N] {f : M → N} (hf : Isometry f) (hf_inj : Function.Injective f)
    (F : Finset M) (t : ℝ) : HasMetricMagAt (F.map ⟨f, hf_inj⟩) t ↔ HasMetricMagAt F t := by
  rw [hasMetricMagAt_def, hasMetricMagAt_def, ← similarityMatrix_map_submatrix hf hf_inj F]
  exact (Matrix.hasMagnitude_submatrix_equiv (mapSubtypeEquiv ⟨f, hf_inj⟩ F) _).symm

end IsometryInvariance
end Metric
end
