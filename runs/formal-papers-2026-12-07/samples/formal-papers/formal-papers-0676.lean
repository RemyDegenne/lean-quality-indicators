public section

namespace Papers.arxiv_2606_29404

theorem polymerBoltzmann_finsetConfig {X : Type*} (p : Finset (Polymer X)) :
    polymerBoltzmann (finsetConfig p) =
      @ite _ ((p : Set (Polymer X)).PairwiseDisjoint Subtype.val)
        (Classical.propDecidable _) (1 : ℂ) 0 := by
  have hsupp : (finsetConfig p).support = p := by
    ext P; rw [Finsupp.mem_support_iff, finsetConfig_apply]; split_ifs with hP <;> simp [hP]
  rw [polymerBoltzmann_eq_ite, hsupp]
  exact ite_classical_congr (and_iff_right (isSimpleConfig_finsetConfig p)) (1 : ℂ) 0

end Papers.arxiv_2606_29404
end
