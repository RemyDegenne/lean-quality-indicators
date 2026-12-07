@[expose] public section

open Function Set TopologicalSpace Topology

namespace Descriptive

section CountableClopenBasisAndLexOrder

variable {X : Type*}

lemma clopenLexLT_irrefl (B : ℕ → Set X) (x : X) : ¬ ClopenLexLT B x x :=
  fun ⟨_, _, hx₁, hx₂⟩ ↦ hx₁ hx₂

end CountableClopenBasisAndLexOrder
end Descriptive
end
