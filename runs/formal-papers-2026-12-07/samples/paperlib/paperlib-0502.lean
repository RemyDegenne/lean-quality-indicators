public section

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory MeasureTheory Real

open scoped ENNReal NNReal _root_.ProbabilityTheory

section RademacherSphereVec

theorem mem_sphere_rademacherSphereVec {d : ℕ} (hd : 1 ≤ d) (u : Fin d → Bool) :
    rademacherSphereVec d u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  simp [norm_rademacherSphereVec hd u]

end RademacherSphereVec
end PaperLib.ProbabilityTheory
end
