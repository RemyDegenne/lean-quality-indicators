namespace Papers.arxiv_2410_11247

open MeasureTheory

@[expose] public section

section InvertibleXNetArchitecture

theorem cycleConsistencyRisk_absError_prob_le {V P Z : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup P] [MetricSpace Z] [MeasurableSpace V] [MeasurableSpace P]
    (X : InvertibleXNetBridge V P Z) {KdP Kfwd KdV Kinv : NNReal} {δV εP δP εV : ℝ}
    (hDecP : LipschitzWith KdP X.waveAE.decode) (hFwd : LipschitzWith Kfwd X.iuNet)
    (hLatV : ∀ z, dist (X.velAE.latentRoundTrip z) z ≤ δV)
    (hReconP : X.waveAE.HasMetricReconBound εP) (hDecV : LipschitzWith KdV X.velAE.decode)
    (hInv : LipschitzWith Kinv X.iuNet.symm)
    (hLatP : ∀ z, dist (X.waveAE.latentRoundTrip z) z ≤ δP)
    (hReconV : X.velAE.HasMetricReconBound εV) (q : Measure (V × P)) [IsProbabilityMeasure q] :
    cycleConsistencyRisk X absErrorLoss absErrorLoss q ≤
      (KdP : ℝ) * (Kfwd : ℝ) * δV + εP + ((KdV : ℝ) * (Kinv : ℝ) * δP + εV) := by
  have h := cycleConsistencyRisk_absError_le X hDecP hFwd hLatV hReconP hDecV hInv hLatP hReconV q
  rwa [Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one] at h

end InvertibleXNetArchitecture
end
end Papers.arxiv_2410_11247
