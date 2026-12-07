public section

open Filter Set Finset

open scoped NNReal Topology

namespace PaperLib.Matrix

open _root_.Matrix

section SphericalSection

variable {m n : Type*} [Fintype n]

lemma sphericalSectionConst_def (q : ℝ) (A : Matrix m n ℝ) :
    sphericalSectionConst q A =
      sInf (sphericalSectionRatio q '' {v : n → ℝ | v ∈ LinearMap.ker A.mulVecLin ∧ v ≠ 0}) := by
  unfold sphericalSectionConst; rfl

end SphericalSection
end PaperLib.Matrix
end
