public section

open Filter Set Topology

open scoped ZeroAtInfty

namespace PaperLib.SchauderBasis

open _root_.SchauderBasis

section CoordBKSpace

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

@[simp, grind =]
theorem coordToSeqLM_basis (B : SchauderBasis 𝕜 X) (k : ℕ) :
    coordToSeqLM B (B k) = SequenceSpace.unitSeq k := by
  ext n
  simp [coordToSeqLM_apply, B.ortho, SequenceSpace.unitSeq_apply, Pi.single_apply]

end CoordBKSpace
end PaperLib.SchauderBasis
end
