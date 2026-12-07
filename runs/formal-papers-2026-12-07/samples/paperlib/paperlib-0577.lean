namespace Optimization.GameTheory.Equilibrium

public section

section HierarchyAndGeometry

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]

theorem isCompact_setOf_correlatedEquilibrium_weights (G : FiniteNormalFormGame ι A) :
    IsCompact {w : (∀ j, A j) → ℝ | (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧
      ∀ i (φ : A i → A i), ∑ a, w a * G.payoff i (Function.update a i (φ (a i))) ≤
        ∑ a, w a * G.payoff i a} :=
  GameTheory.isCompact_setOf_correlatedEquilibrium_weights G.payoff

end HierarchyAndGeometry
end
end Optimization.GameTheory.Equilibrium
