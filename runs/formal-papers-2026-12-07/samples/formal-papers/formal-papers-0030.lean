public section

namespace Papers.arxiv_2103_00646

open Finset

section SemiregularActions

lemma autOrbitFinset_disjoint_of_ne {G : Type*} [AddGroup G] [Fintype G]
    {A : Subgroup (Multiplicative (G ≃+ G))} {g₁ g₂ : G}
    (hne : autOrbitFinset A g₁ ≠ autOrbitFinset A g₂) :
    Disjoint (autOrbitFinset A g₁) (autOrbitFinset A g₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((autOrbitFinset_eq_of_mem hx₁).symm.trans (autOrbitFinset_eq_of_mem hx₂))

end SemiregularActions
end Papers.arxiv_2103_00646
end
