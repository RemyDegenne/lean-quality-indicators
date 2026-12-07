public section

namespace Papers.arxiv_2609_11749

open Matrix Finset Filter

open scoped Topology

section GlobalBoundsP2

variable {N : ℕ}

@[simp]
lemma isGlobalMinP2_iff {D : Matrix (Fin N) (Fin N) ℝ} {rC : ℝ} {rHat : Fin N → ℝ}
    {γ β T : ℝ} {xHat : Fin N → ℝ} :
    IsGlobalMinP2 D rC rHat γ β T xHat ↔
      xHat ∈ feasibleSetP2 D T ∧
        ∀ x ∈ feasibleSetP2 D T, objP2 D rC rHat γ β xHat ≤ objP2 D rC rHat γ β x :=
  Iff.rfl

end GlobalBoundsP2
end Papers.arxiv_2609_11749
end
