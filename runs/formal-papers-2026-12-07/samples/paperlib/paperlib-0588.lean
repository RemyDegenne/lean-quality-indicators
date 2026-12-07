public section

noncomputable section

open Set

open scoped NNReal InnerProductSpace InnerProduct

namespace PaperLib.Optimization

section KKTTriples

variable {X₁ X₂ W : Type*}
  [NormedAddCommGroup X₁] [InnerProductSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup X₂] [InnerProductSpace ℝ X₂] [CompleteSpace X₂]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

theorem isTwoBlockKKT_coe_iff {f : X₁ → ℝ} {g : X₂ → ℝ}
    {A : X₁ →L[ℝ] W} {B : X₂ →L[ℝ] W} {c : W} {wStar : X₁ × X₂ × W} :
    IsTwoBlockKKT (fun x ↦ (f x : EReal)) (fun y ↦ (g y : EReal)) A B c wStar ↔
      A wStar.1 + B wStar.2.1 = c ∧
        (∀ x, f wStar.1 + ⟪x - wStar.1, -(A.adjoint wStar.2.2)⟫_ℝ ≤ f x) ∧
        (∀ y, g wStar.2.1 + ⟪y - wStar.2.1, -(B.adjoint wStar.2.2)⟫_ℝ ≤ g y) := by
  simp only [isTwoBlockKKT_def, TauCeti.mem_subdifferential_coe_iff, innerₗ_apply_apply]

end KKTTriples
end PaperLib.Optimization
end
end
