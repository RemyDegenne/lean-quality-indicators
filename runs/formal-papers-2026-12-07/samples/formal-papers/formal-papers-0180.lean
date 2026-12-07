public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2006_12159

section RadiometerModel

theorem willieReceivedSignalH0_def (P_B : ℝ) (h_BW x_B n_W : ℂ) :
    willieReceivedSignalH0 P_B h_BW x_B n_W = (Real.sqrt P_B : ℂ) * h_BW * x_B + n_W :=
  (rfl)

end RadiometerModel
end Papers.arxiv_2006_12159
end
end
