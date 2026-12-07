public section

open Finset LaurentPolynomial TauCeti

namespace KnotTheory.DiagramKhovanovInterop

section CrossingBoundAndTrefoilBridge

theorem pdGaussGrid_separation_witnesses :
    (hopfLinkCode.toPDCode.IsPlanar ∧ hopfLinkCode.toPDCode.componentCount = 2 ∧
      hopfLinkCode.totalSelfWrithe = 0 ∧ hopfLinkCode.doubledTotalLinkingNumber = 2 ∧
      hopfLinkCode.toPDCode.allALoopCount = 2 ∧ hopfLinkCode.toPDCode.allBLoopCount = 2) ∧
    (BasedOrientedGaussCode.gaussNagyFiveCrossing.IsCanonical ∧
      BasedOrientedGaussCode.gaussNagyFiveCrossing.IsAlternating ∧
      BasedOrientedGaussCode.gaussNagyFiveCrossing.IsEven ∧
      ¬ BasedOrientedGaussCode.gaussNagyFiveCrossing.IsPlanar ∧
      BasedOrientedGaussCode.gaussNagyFiveCrossing.toOrientedPDCode.toPDCode.faceCount = 5) ∧
    ((GridDiagram.torusLink 1 2).IsKnot ∧ (GridDiagram.torusLink 1 2).crossings.card = 3 ∧
      (GridDiagram.torusLink 1 2).writhe = -3 ∧
      (GridDiagram.isKnot_torusLink_one_two.gaussCode 0).toOrientedPDCode.jonesPolynomial =
        T (-2) + T (-6) - T (-8)) ∧
    ((bipartiteGrid 2).crossings.card = 4 ∧
      (bipartiteGrid 2).crossings.card = 4 * (4 - 2) / 2) := by
  refine ⟨⟨isPlanar_hopfLinkCode, componentCount_hopfLinkCode, totalSelfWrithe_hopfLinkCode,
      doubledTotalLinkingNumber_hopfLinkCode, allALoopCount_hopfLinkCode,
      allBLoopCount_hopfLinkCode⟩,
    ⟨BasedOrientedGaussCode.isCanonical_gaussNagyFiveCrossing,
      BasedOrientedGaussCode.isAlternating_gaussNagyFiveCrossing,
      BasedOrientedGaussCode.isEven_gaussNagyFiveCrossing,
      BasedOrientedGaussCode.not_isPlanar_gaussNagyFiveCrossing,
      BasedOrientedGaussCode.faceCount_gaussNagyFiveCrossing⟩,
    ⟨GridDiagram.isKnot_torusLink_one_two, GridDiagram.card_crossings_torusLink_one_two,
      by rw [← GridDiagram.isKnot_torusLink_one_two.writhe_gaussCode_eq_writhe 0]
         exact GridDiagram.writhe_gaussCode_torusLink_one_two 0,
      (torusLinkOneTwo_gaussCode_writhe_and_jones 0).2⟩,
    ⟨by simpa using bipartiteGrid_crossings_card 2,
      by simpa using gridDiagram_crossingCount_bound_sharp 2⟩⟩

end CrossingBoundAndTrefoilBridge
end KnotTheory.DiagramKhovanovInterop
end
