public section

namespace Papers.arxiv_2407_13788

open scoped Polynomial

section PackedPolySpecs

theorem coeff_packedToPoly (B L : ℕ) (pn : ℕ × ℕ) (j : ℕ) :
    (packedToPoly B L pn).coeff j =
      if j < L then (packedSlot B pn.1 j : ℤ) - (packedSlot B pn.2 j : ℤ) else 0 := by
  rw [packedToPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with hj
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right hij.symm)
      (fun h ↦ absurd (Finset.mem_range.mpr hj) h), ite_eq_left rfl]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [ite_eq_right]
    intro hij
    subst hij
    exact hj (Finset.mem_range.mp hi)

end PackedPolySpecs
end Papers.arxiv_2407_13788
end
