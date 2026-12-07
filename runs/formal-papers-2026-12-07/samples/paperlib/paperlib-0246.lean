public section

namespace SimpleGraph

section ComplementedClasses

variable {V W : Type*}

theorem hasUniqueComplement_def (G : SimpleGraph V) :
    G.HasUniqueComplement = ∀ u : V, ∃! v : V, G.IsOrthogonal u v :=
  rfl

end ComplementedClasses
end SimpleGraph
end
