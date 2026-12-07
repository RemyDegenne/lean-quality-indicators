public section

namespace Papers.arxiv_2605_19552

open Asymptotics Filter MeasureTheory

open scoped Topology

section GaussianGVApproximation

theorem gvGaussianXi_pos {V : ℝ} (hV : 0 < V) : 0 < gvGaussianXi V := by
  rw [gvGaussianXi_def]; positivity [Real.pi_pos]

end GaussianGVApproximation
end Papers.arxiv_2605_19552
end
