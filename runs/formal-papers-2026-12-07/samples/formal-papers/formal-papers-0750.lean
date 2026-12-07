@[expose] public section

open scoped Matrix Kronecker

open _root_.AssociationScheme

namespace Papers.arxiv_2405_10491

namespace AssociationScheme

section ElemAbelGroupAndRel

lemma elemAbelBilin_add_left (m : ℕ) (x₁ x₂ y : Fin m → ZMod 2) :
    elemAbelBilin m (x₁ + x₂) y = elemAbelBilin m x₁ y + elemAbelBilin m x₂ y := by
  simp only [elemAbelBilin_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

end ElemAbelGroupAndRel
end AssociationScheme
end Papers.arxiv_2405_10491
end
