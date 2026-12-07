public section

namespace PaperLib

open _root_.Semigroup

open scoped RightActions

namespace Semigroup

open scoped ActTensor

theorem IsFactorizable.isStrictLocalIso_mulMapHom {S : Type*} [Semigroup S]
    (hS : IsFactorizable S) : IsStrictLocalIso (ActTensor.mulMapHom S) := by
  rw [isStrictLocalIso_iff]; refine ⟨ActTensor.mulMapHom_isAlmostInjective S, fun s ↦ ?_⟩
  obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s; exact ⟨s₁ ⊗ₛ s₂, rfl⟩

end Semigroup
end PaperLib
end
