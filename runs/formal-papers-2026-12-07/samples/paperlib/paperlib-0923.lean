namespace PaperLib.MeasureTheory

public section

section BoundedLip

open Set

variable {E : Type*} [PseudoMetricSpace E]

lemma isBoundedLip_zero : IsBoundedLip (0 : E → ℝ) :=
  isBoundedLip_const 0

end BoundedLip
end
end PaperLib.MeasureTheory
