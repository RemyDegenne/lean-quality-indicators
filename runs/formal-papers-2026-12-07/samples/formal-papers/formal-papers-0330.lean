public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

open scoped ENNReal NNReal Real

namespace Papers.arxiv_2407_21212

@[simp] theorem hardyCounterRemarkK_apply_of_notMem (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hardyCounterRemarkK p hp0 hp1 z = 0 :=
  (hardyCounterRemarkK p hp0 hp1).eq_zero_of_notMem hz

end Papers.arxiv_2407_21212
end
end
