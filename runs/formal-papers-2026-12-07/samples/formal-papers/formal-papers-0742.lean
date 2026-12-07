public section

open Filter Set Topology

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2202_00509

section Assumptions

section ConvexityAssumptions

section CC

variable {E₁ E₂ : Type*} [AddCommMonoid E₁] [Module ℝ E₁]
  [AddCommMonoid E₂] [Module ℝ E₂] {m n : ℕ}

theorem isGlobalConvexConcave_iff {f : Fin m → Fin n → E₁ → E₂ → ℝ} :
    IsGlobalConvexConcave f ↔
      (∀ y : E₂, ConvexOn ℝ Set.univ (fun x ↦ globalObjective f x y)) ∧
        (∀ x : E₁, ConcaveOn ℝ Set.univ (fun y ↦ globalObjective f x y)) := by exact Iff.rfl

end CC
end ConvexityAssumptions
end Assumptions
end Papers.arxiv_2202_00509
end
