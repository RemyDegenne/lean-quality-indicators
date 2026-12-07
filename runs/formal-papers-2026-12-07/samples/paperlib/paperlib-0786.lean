@[expose] public section

noncomputable section

namespace Matrix

open scoped InnerProductSpace Matrix.Norms.Frobenius

section DistanceAndProjections

@[grind =] theorem mem_bandedToeplitzNormalSet_iff {n k : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} :
    N ∈ bandedToeplitzNormalSet n k ↔ N.IsToeplitz ∧ N.IsBanded k ∧ Nᵀ * N = N * Nᵀ :=
  Iff.rfl

end DistanceAndProjections
end Matrix
end
end
