@[expose] public section

open Filter MeasureTheory Set Real PaperLib.ProbabilityTheory.MicroscopicLimit

open scoped NNReal ENNReal Topology ProbabilityTheory ContDiff BoundedContinuousFunction

namespace ProbabilityTheory.MicroscopicLimit

section PosUpgradedBoundsAndError

lemma lineSpatialPairing_pos_cadlag_grid {Ω : Type*} {T : ℝ} (hT : 0 < T)
    {N : ℕ} (Z' : ℝ → ℤ → Ω → ℝ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hsupp : HasCompactSupport ψ) {ε : ℝ} (hε : 0 < ε) (_hεT : ε ≤ T)
    (haN : posStartTime T N ≤ ε) (om : Ω) :
    IsCadlag (fun r : Icc ε T ↦
      lineSpatialPairing
        (piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
          ⟨r.1, hε.trans_le r.2.1, r.2.2⟩) ψ) := by
  have heq : (fun r : Icc ε T ↦
      lineSpatialPairing
        (piecewiseTimeInterpPos (posStartTime_pos hT N) (posStartTime_lt hT N) (N ^ 3 + 1)
          (fun k ↦ spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om))
          ⟨r.1, hε.trans_le r.2.1, r.2.2⟩) ψ) =
      fun r : Icc ε T ↦ ∑ k : Fin ((N ^ 3 + 1) + 1),
        hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1 r.1 *
          lineSpatialPairing (spatialLinearInterp N
            (Z' ((N : ℝ) ^ 2 * timeGridPt (posStartTime T N) T (N ^ 3 + 1) k.1) · om)) ψ := by
    ext r
    exact lineSpatialPairing_piecewiseTimeInterpPos hT Z' ψ hψ hsupp
      ⟨r.1, hε.trans_le r.2.1, r.2.2⟩ (haN.trans r.2.1) om
  rw [heq]
  exact Continuous.isCadlag (continuous_finset_sum_pos Finset.univ _ fun k _ ↦
    ((continuous_hatWeight (posStartTime T N) T (N ^ 3 + 1) k.1).comp
      continuous_subtype_val).mul continuous_const)

end PosUpgradedBoundsAndError
end ProbabilityTheory.MicroscopicLimit
end
