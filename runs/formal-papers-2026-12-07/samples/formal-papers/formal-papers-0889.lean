public section

noncomputable section

namespace Papers.arxiv_2401_08642

open Complex Filter InnerProductSpace Submodule

open scoped ComplexConjugate Topology InnerProductSpace ENNReal

universe u

section StationarySubspaces

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

section CompleteShift

variable [CompleteSpace H]

theorem mem_pastSubspace_succ_iff {X : ℕ → ℤ → H} (hX : IsHilbertStationary X)
    (q : ℤ) (v : fullSubspace X) :
    (unitaryShift hX v : H) ∈ pastSubspace X (q + 1) ↔ (v : H) ∈ pastSubspace X q :=
  ⟨fun hv ↦ by simpa using pastSubspace_map_mem (unitaryShift hX).symm (fun k j hj ↦ by
      rw [unitaryShift_symm_apply_gen]; exact mem_pastSubspace_of_le X k (by omega)) hv,
    pastSubspace_map_mem (unitaryShift hX) fun k j hj ↦ by
      rw [unitaryShift_apply_gen]; exact mem_pastSubspace_of_le X k (by omega)⟩

end CompleteShift
end StationarySubspaces
end Papers.arxiv_2401_08642
end
end
