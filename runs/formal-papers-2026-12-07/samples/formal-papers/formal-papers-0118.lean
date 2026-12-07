noncomputable section

public section

namespace Papers.arxiv_2110_10932

open MeasureTheory ProbabilityTheory Set TauCeti

open scoped ENNReal InnerProductSpace

section SubspaceDetourPlans

lemma mongeKnothePlan_def {Hp Hq : Type*} [NormedAddCommGroup Hp] [InnerProductSpace ℝ Hp]
    [MeasurableSpace Hp] [NormedAddCommGroup Hq] [InnerProductSpace ℝ Hq] [MeasurableSpace Hq]
    (E : Submodule ℝ Hp) (F : Submodule ℝ Hq)
    [E.HasOrthogonalProjection] [F.HasOrthogonalProjection]
    (γEF : Measure (E × F)) (γBot : Kernel (E × F) (Eᗮ × Fᗮ)) :
    mongeKnothePlan E F γEF γBot = (γEF ⊗ₘ γBot).map (subspacePairEquiv E F).symm := by rfl

end SubspaceDetourPlans
end Papers.arxiv_2110_10932
end
end
