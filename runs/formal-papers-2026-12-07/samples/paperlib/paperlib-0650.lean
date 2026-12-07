public section

open Filter

namespace SimpleGraph

section Conjectures

theorem treewidthTwoBootstrapLinearConjecture_iff :
    TreewidthTwoBootstrapLinearConjecture ↔ ∀ {W : Type} [Fintype W] {H : SimpleGraph W},
      H.treewidth ≤ 2 →
        (fun n : ℕ ↦ (maxBootstrapTime H n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (n : ℝ) := Iff.rfl

end Conjectures
end SimpleGraph
end
