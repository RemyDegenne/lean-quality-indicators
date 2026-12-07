public section

namespace Papers.arxiv_2103_17029

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.Frobenius

universe u

section MultiMatrixModel

variable {N m : ℕ} {d₁ d₂ : Fin m → Type u} [∀ p, Fintype (d₁ p)] [∀ p, Fintype (d₂ p)]

theorem eqOn_Ici_of_hasDerivWithinAt_mmRhs
    {B : Fin N → (p : Fin m) → Matrix (d₁ p × d₂ p) (d₁ p × d₂ p) ℂ} {κ₁ κ₂ : ℝ}
    {U₁ U₂ : ℝ → Fin N → (p : Fin m) → Matrix (d₁ p) (d₂ p) ℂ}
    (h₁ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U₁ (mmRhs B κ₁ κ₂ (U₁ t)) (Set.Ici 0) t)
    (h₂ : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt U₂ (mmRhs B κ₁ κ₂ (U₂ t)) (Set.Ici 0) t)
    (h0 : U₁ 0 = U₂ 0) : Set.EqOn U₁ U₂ (Set.Ici 0) :=
  ODE.eqOn_Ici_of_contDiffOn_open isOpen_univ (contDiff_mmRhs B κ₁ κ₂).contDiffOn
    (fun t ht ↦ ⟨Set.mem_univ _, h₁ t ht⟩) (fun t ht ↦ ⟨Set.mem_univ _, h₂ t ht⟩) h0

end MultiMatrixModel
end Papers.arxiv_2103_17029
end
