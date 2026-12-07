public section

namespace Papers.arxiv_2507_22386

open TauCeti TauCeti.YoungTableau

open scoped BigOperators

section IdealAndSignTranspose

@[simp] theorem mem_spechtIdealCommRing_iff (R : Type*) [CommRing R] {μ : YoungDiagram}
    (t : YoungTableau μ) (x : MonoidAlgebra R (Equiv.Perm (Fin μ.card))) :
    x ∈ spechtIdealCommRing R t ↔
      ∃ a : MonoidAlgebra R (Equiv.Perm (Fin μ.card)), a * youngSymmetrizer (R := R) t = x := by
  rw [spechtIdealCommRing, Ideal.mem_span_singleton']

end IdealAndSignTranspose
end Papers.arxiv_2507_22386
end
