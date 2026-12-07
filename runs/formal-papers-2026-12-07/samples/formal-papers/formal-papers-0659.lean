public section

namespace Papers.arxiv_2408_02424

open scoped Finset Polynomial

open scoped Papers.arxiv_2408_02424

section QTypeBIdentities

variable {R : Type*} [CommSemiring R]

theorem qTypeBMahonian_symm (q : Rˣ) (n : ℕ) (k : ℤ) :
    qTypeBMahonian (q : R) n k =
      (q : R) ^ (n * (n + 1) * (4 * n - 1) / 6) *
        qTypeBMahonian ((q⁻¹ : Rˣ) : R) n ((n ^ 2 : ℤ) - k) := by
  rw [qTypeBMahonian_def, qTypeBMahonian_def, Finset.mul_sum]
  refine Finset.sum_bij (fun π _ ↦ longestTypeBElem n * π) (fun π hπ ↦ ?_)
    (fun _ _ _ _ h ↦ mul_left_cancel h) (fun σ hσ ↦ ?_) (fun π _ ↦ ?_)
  · rw [mem_typeBInvSet_iff] at hπ ⊢
    have hadd : (typeBInv (longestTypeBElem n * π) : ℤ) + (typeBInv π : ℤ) = (n ^ 2 : ℤ) := by
      exact_mod_cast typeBInv_longestTypeBElem_mul_add π
    omega
  · rw [mem_typeBInvSet_iff] at hσ
    refine ⟨longestTypeBElem n * σ, ?_, by rw [← mul_assoc, longestTypeBElem_mul_self, one_mul]⟩
    rw [mem_typeBInvSet_iff]
    have hadd : (typeBInv (longestTypeBElem n * σ) : ℤ) + (typeBInv σ : ℤ) = (n ^ 2 : ℤ) := by
      exact_mod_cast typeBInv_longestTypeBElem_mul_add σ
    omega
  · rw [← typeBWeight_longestTypeBElem_mul_add π, pow_add]
    calc
      (q : R) ^ typeBWeight π =
          ((q : R) * ((q⁻¹ : Rˣ) : R)) ^ typeBWeight (longestTypeBElem n * π) *
            (q : R) ^ typeBWeight π := by rw [q.mul_inv, one_pow, one_mul]
      _ = ((q : R) ^ typeBWeight (longestTypeBElem n * π) * (q : R) ^ typeBWeight π) *
            ((q⁻¹ : Rˣ) : R) ^ typeBWeight (longestTypeBElem n * π) := by rw [mul_pow]; ring

end QTypeBIdentities
end Papers.arxiv_2408_02424
end
