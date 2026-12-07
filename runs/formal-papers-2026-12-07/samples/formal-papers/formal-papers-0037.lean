@[expose] public section

namespace Papers.arxiv_2405_04625

scoped instance instDistribLatticeIcc {α : Type*} [DistribLattice α] {a b : α} :
    DistribLattice (Set.Icc a b) where
  le_sup_inf _ _ _ := le_sup_inf

scoped instance instFactLeTop {α : Type*} [LE α] [OrderTop α] (a : α) :
    Fact (a ≤ ⊤) := ⟨le_top⟩

namespace Order

namespace StrongAlgebra

section OpenClosed

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

theorem inf_neg_top_eq_inf_neg_of_isOpen {SA : StrongAlgebra A} (hSA : SA.IsOpen) (a : A) :
    a ⊓ SA.neg ⊤ = a ⊓ SA.neg a := by
  refine le_antisymm (inf_le_inf_left a (SA.neg_top_le_neg a)) (le_inf inf_le_left ?_)
  exact (inf_le_inf_right (SA.neg a) (SA.le_imp_of_isOpen hSA a ⊤)).trans (SA.imp_trans ⊤ a ⊥)

end OpenClosed
end StrongAlgebra
end Order
end Papers.arxiv_2405_04625
end
