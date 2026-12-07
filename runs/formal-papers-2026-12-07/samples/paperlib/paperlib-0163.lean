public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module Set

open scoped EuclideanGeometry InnerProductSpace Pointwise RealInnerProductSpace

namespace Convex

section FaceProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Measure

variable [MeasurableSpace E] [BorelSpace E]

@[simp]
theorem OrientedBox.maxFaceProjArea_vadd_box (v : E) (B : OrientedBox E) (S : Set E) :
    (B.vadd v).maxFaceProjArea S = B.maxFaceProjArea S := by rfl

end Measure
end FaceProjections
end Convex
end
end
