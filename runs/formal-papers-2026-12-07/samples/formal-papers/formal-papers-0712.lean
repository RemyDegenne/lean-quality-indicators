namespace Papers.arxiv_2510_26874

open Filter Matrix Polynomial

open scoped Topology

public section

theorem softHard_recursion_isUnit (z₂ z₃ z₄ eps : ℂ) (k : ℕ)
    (hk : (k : ℂ) + 1 + 2 * eps ≠ 0) :
    IsUnit (((k : ℂ) + 1) • (1 : Matrix (Fin 6) (Fin 6) ℂ) - softResidueOm1 z₂ z₃ z₄ eps).det := by
  rw [shifted_residue_det]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 (by exact_mod_cast Nat.succ_ne_zero k))
    (pow_ne_zero 3 hk))

end
end Papers.arxiv_2510_26874
