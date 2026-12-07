public section

open scoped BigOperators

namespace Optimization

open ProbabilityTheory TauCeti

section TwoAssortmentPairs

variable {α : Type*}

@[simp, grind =] theorem mem_twoAssortmentPairs [DecidableEq α] {S₁ S₂ : Finset α} {p : α × α} :
    p ∈ twoAssortmentPairs S₁ S₂ ↔
      p.1 ∈ S₁ ∧ p.2 ∈ S₂ ∧ (p.1 ∉ S₂ ∨ p.2 ∉ S₁ ∨ p.1 = p.2) := by
  rcases p with ⟨i₁, i₂⟩
  simp only [twoAssortmentPairs_def, Finset.mem_union, Finset.mem_product, Finset.mem_sdiff,
    Finset.mem_image, Finset.mem_inter, Prod.mk.injEq]
  constructor
  · rintro ((⟨⟨_, _⟩, _⟩ | ⟨_, _, _⟩) | ⟨_, ⟨_, _⟩, rfl, rfl⟩) <;> tauto
  · rintro ⟨h1, h2, h1n2 | h2n1 | rfl⟩
    · exact Or.inl (Or.inl ⟨⟨h1, h1n2⟩, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2, h2n1⟩)
    · by_cases h12 : i₁ ∈ S₂ <;>
        [exact Or.inr ⟨i₁, ⟨h1, h12⟩, rfl, rfl⟩; exact Or.inl (Or.inl ⟨⟨h1, h12⟩, h2⟩)]

end TwoAssortmentPairs
end Optimization
end
