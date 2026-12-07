public section

namespace Papers.arxiv_2405_10990

open MeasureTheory Complex

open scoped RealInnerProductSpace FourierTransform MatrixGroups

theorem paperTwoSidedConvRhs_apply (f g : SpaceTime → STA) (x : SpaceTime) :
    paperTwoSidedConvRhs f g x = eightTermSplitConv f g x := by rfl

end Papers.arxiv_2405_10990
end
