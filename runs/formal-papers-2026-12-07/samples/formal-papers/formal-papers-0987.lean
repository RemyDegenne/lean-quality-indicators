public section

namespace Papers.arxiv_0906_0147

open Filter Topology

universe u

theorem isPositiveLattice_of_le {L : Type*} [CompleteLattice L] {c : L → L}
    {S : LatticeSigmaAlgebra L c} {ν : L → EReal} {A B : L}
    (hA : IsPositiveLattice S ν A) (hB : B ∈ S) (hBA : B ≤ A) :
    IsPositiveLattice S ν B := by
  rw [isPositiveLattice_iff] at hA ⊢
  exact ⟨hB, fun E hE hEB ↦ hA.2 hE (hEB.trans hBA)⟩

end Papers.arxiv_0906_0147
end
