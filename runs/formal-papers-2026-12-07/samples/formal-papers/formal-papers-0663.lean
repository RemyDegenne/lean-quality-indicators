@[expose] public section

namespace Papers.arxiv_2205_12632

noncomputable section

open Matrix

open scoped BigOperators

section DualizationConvexification

section DualizationTheorems

local instance instDecidableEqRevQIdx {X U W : Type*}
    [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    DecidableEq (W ⊕ (U ⊕ X ⊕ Unit)) := inferInstance

local instance instDecidableEqRevAugSubIdx {X U W : Type*}
    [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    DecidableEq ((W ⊕ (U ⊕ X ⊕ Unit)) ⊕ QIdx X U W) := inferInstance

local instance instDecidableEqPrimalAugTargetIdx {X U W : Type*}
    [DecidableEq X] [DecidableEq U] [DecidableEq W] :
    DecidableEq ((Unit ⊕ X) ⊕ ((W ⊕ (U ⊕ X ⊕ Unit)) ⊕ QIdx X U W)) := inferInstance

variable {X U W : Type*}
  [Fintype X] [Fintype U] [Fintype W] [DecidableEq X] [DecidableEq W]

theorem posDef_and_isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI [DecidableEq U]
    {Q M : Matrix (QIdx X U W) (QIdx X U W) ℝ} {P : Matrix (Unit ⊕ X) (Unit ⊕ X) ℝ}
    {K : Matrix U (Unit ⊕ X) ℝ} (hQ : Q.IsSymm) (hM : M.IsSymm) :
    P.PosDef ∧ IsBackwardLMIFeasible Q M P K ∧ (regularityBlock M Q).PosDef ↔
      (dualAugSchurLMI P K (revMultiplierMatrix M)⁻¹ Q⁻¹).PosDef ∧
        (-((revMultiplierMatrix M)⁻¹).toBlocks₁₁).PosDef :=
  ⟨fun ⟨hP, h⟩ ↦ (isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI hQ hM hP).mp h,
    fun h ↦ have hP := dualAugSchurLMI_posDef_to_posDef h.1
      ⟨hP, (isBackwardLMIFeasible_and_regularity_iff_dualAugSchurLMI hQ hM hP).mpr h⟩⟩

end DualizationTheorems
end DualizationConvexification
end
end Papers.arxiv_2205_12632
end
