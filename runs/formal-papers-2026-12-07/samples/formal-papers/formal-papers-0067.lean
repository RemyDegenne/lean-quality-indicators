@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

namespace Sequent

section Freshness

variable {ObjLbl FeatLbl : Type u} {PropVar : Type w}

theorem ObjFresh.mono {a : ObjLbl} {Γ₁ Γ₂ Δ₁ Δ₂ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    (hΓ : Γ₁ ≤ Γ₂) (hΔ : Δ₁ ≤ Δ₂) (h : ObjFresh a Γ₂ Δ₂) : ObjFresh a Γ₁ Δ₁ :=
  ⟨fun γ hγ ↦ h.1 γ (Multiset.mem_of_le hΓ hγ), fun δ hδ ↦ h.2 δ (Multiset.mem_of_le hΔ hδ)⟩

end Freshness
end Sequent
end Papers.arxiv_2401_10143
end
