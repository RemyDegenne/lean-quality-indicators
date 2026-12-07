public section

namespace Papers.arxiv_2303_01643

open CategoryTheory FintypeCat PaperLib.FintypeCat

namespace PetriNet

section CoreOperations

@[grind =] theorem sum_src_inl_inr {S₁ S₂ : FintypeCat.{0}} (P : PetriNet S₁)
    (Q : PetriNet S₂) (τ : P.transitions) (σ : S₂) :
    (P.sum Q).src (Sum.inl τ) (Sum.inr σ) = 0 := by
  rw [sum_src_inl, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h)]

end CoreOperations
end PetriNet
end Papers.arxiv_2303_01643
end
