@[expose] public section

namespace Papers.arxiv_2605_12849

open PaperLib

open scoped Matrix

section SupportAndSelfCoefficients

variable {R : Type*} [CommRing R] {n r : ℕ}
  {θ : CanonicalInflatedAlgebra R n r →ₗ[R] CanonicalInflatedAlgebra R n r}

theorem commutingMap_apply_canonicalUnit_offDiag (hθ : θ.IsCommutingMap) {i j : Fin n}
    (hij : i ≠ j) :
    θ (canonicalUnit R n r i j) =
      ∑ x ∈ activeIndices n r, structConst θ i j x x • canonicalUnit R n r x x +
        structConst θ i j i j • canonicalUnit R n r i j +
        ∑ xy ∈ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j),
          structConst θ i j xy.1 xy.2 • canonicalUnit R n r xy.1 xy.2 := by
  apply Matrix.MunnAlgebra.ext; ext u v
  rw [toMatrix_apply_canonicalUnit_eq_structConst, Matrix.MunnAlgebra.toMatrix_add,
    Matrix.MunnAlgebra.toMatrix_add, Matrix.add_apply, Matrix.add_apply,
    toMatrix_sum_activeIndices_diag_apply, Matrix.MunnAlgebra.toMatrix_smul, Matrix.smul_apply,
    toMatrix_canonicalUnit_apply, smul_eq_mul, toMatrix_sum_finset_pair_apply]
  by_cases hp : (u, v) = (i, j)
  · cases hp
    have hij_erase : (i, j) ∉ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j) :=
      Finset.notMem_erase _ _
    simp [hij, hij_erase]
  · have hnot_ij : ¬ (i = u ∧ j = v) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1.symm h2.symm)
    rcases mem_active_or_mem_inactive u with hu | hu
    · have hu_erase : (u, v) ∉ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j) := by
        intro hm
        exact not_mem_inactiveIndices_iff.mpr hu
          (Finset.mem_product.mp (Finset.mem_of_mem_erase hm)).1
      by_cases huv : u = v
      · subst huv; simp [hu, hnot_ij, hu_erase]
      · simp [huv, hnot_ij, hu_erase,
          structConst_eq_zero_of_ne_of_pair_ne hθ i j huv hp (Or.inl hu)]
    · have hu_not : u ∉ activeIndices n r := not_mem_activeIndices_iff.mpr hu
      rcases mem_active_or_mem_inactive v with hv | hv
      · have hv_erase : (u, v) ∉ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j) := by
          intro hm
          exact not_mem_inactiveIndices_iff.mpr hv
            (Finset.mem_product.mp (Finset.mem_of_mem_erase hm)).2
        have huv : u ≠ v := (ne_of_mem_active_of_mem_inactive hv hu).symm
        simp [hu_not, hnot_ij, hv_erase,
          structConst_eq_zero_of_ne_of_pair_ne hθ i j huv hp (Or.inr hv)]
      · have hmem : (u, v) ∈ (inactiveIndices n r ×ˢ inactiveIndices n r).erase (i, j) :=
          Finset.mem_erase.mpr ⟨hp, Finset.mem_product.mpr ⟨hu, hv⟩⟩
        simp [hu_not, hnot_ij, hmem]

end SupportAndSelfCoefficients
end Papers.arxiv_2605_12849
end
