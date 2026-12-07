@[expose] public section

namespace Papers.arxiv_2304_03467

open scoped Pointwise

section LatticeAutomorphisms

@[simp] theorem latticeSAll_inv {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (latticeSAll hn i)⁻¹ = latticeSAll hn i :=
  inv_eq_of_mul_eq_one_right (latticeSAll_mul_self hn i)

end LatticeAutomorphisms
end Papers.arxiv_2304_03467
end
