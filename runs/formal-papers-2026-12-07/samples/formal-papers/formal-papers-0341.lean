@[expose] public section

open scoped ENNReal NNReal

open MeasureTheory

namespace Papers.arxiv_2410_21082

section TwoWingExample

@[simp, grind =]
lemma twoWingSwap_inl (b : Bool) : twoWingSwap (Sum.inl b) = Sum.inl (!b) := rfl

end TwoWingExample
end Papers.arxiv_2410_21082
end
