public section

namespace Papers.arxiv_2105_07692

open scoped Matrix

section CayleyHamilton

theorem exists_pow_eq_sum_of_commRing {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) S) (x : ℕ) :
    ∃ p : Fin n → S, A ^ x = ∑ i : Fin n, p i • A ^ (i : ℕ) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨0, Subsingleton.elim _ _⟩
  · let r : Polynomial S := Polynomial.X ^ x %ₘ A.charpoly
    refine ⟨fun i ↦ r.coeff i.val, ?_⟩
    have hdeg : r.degree < (n : WithBot ℕ) := by
      have hlt := Polynomial.degree_modByMonic_lt (Polynomial.X ^ x) A.charpoly_monic
      simpa [Matrix.charpoly_degree_eq_dim] using hlt
    have hr : r = ∑ i ∈ Finset.range n, Polynomial.C (r.coeff i) * Polynomial.X ^ i := by
      ext k
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hk
      · rfl
      · exact Polynomial.coeff_eq_zero_of_degree_lt
          (lt_of_lt_of_le hdeg (by exact_mod_cast Nat.le_of_not_lt hk))
    calc A ^ x
        = Polynomial.aeval A r := Matrix.pow_eq_aeval_mod_charpoly A x
      _ = Polynomial.aeval A
            (∑ i ∈ Finset.range n, Polynomial.C (r.coeff i) * Polynomial.X ^ i) := by
          rw [← hr]
      _ = ∑ i ∈ Finset.range n, r.coeff i • A ^ i := by
          simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      _ = ∑ i : Fin n, r.coeff i.val • A ^ (i : ℕ) := by
          rw [← Fin.sum_univ_eq_sum_range]

end CayleyHamilton
end Papers.arxiv_2105_07692
end
