@[expose] public section

universe u v w u₁ u₂

open FirstOrder

namespace FirstOrder.Language

namespace Formula

section CellDecomposition

variable {L : Language.{u, v}} {α : Type u₁} {β : Type u₂}

theorem AdmitsWeakDistalDecompIn.not {φ : L.Formula (α ⊕ β)} {M : Type w} [L.Structure M]
    (hφ : φ.AdmitsWeakDistalDecompIn M) :
    AdmitsWeakDistalDecompIn (∼φ : L.Formula (α ⊕ β)) M := by
  rcases hφ with ⟨Ψ, hΨ⟩; exact ⟨Ψ, hΨ.not⟩

end CellDecomposition
end Formula
end FirstOrder.Language
end
