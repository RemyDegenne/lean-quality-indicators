@[expose] public section

open scoped Nat

namespace SimpleGraph

section LeafBijection

variable {V : Type*}

theorem attachLeafTreeEquiv_def {u₀ w : V} (hw : w ≠ u₀)
    (T : {T : SimpleGraph V // T.IsTree ∧ T.neighborSet u₀ = {w}}) :
    attachLeafTreeEquiv hw T =
      ⟨T.1.induce {u₀}ᶜ, T.2.1.induce_compl_singleton_of_neighborSet_eq_singleton T.2.2⟩ :=
  rfl

end LeafBijection
end SimpleGraph
end
