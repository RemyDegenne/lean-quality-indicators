public section

namespace Papers.arxiv_2508_16344

open LinearMap (BilinForm)

open Module Submodule

section IsotropicEnumeration

theorem natCard_symplecticSelfOrthogonal_finrank_eq_of_field
    (F : Type*) [Field F] [Finite F] (m k : ℕ) :
    Nat.card {C : TauCeti.LinearCode F (Fin (2 * m)) |
        IsSymplecticSelfOrthogonal C ∧ Module.finrank F C = k} =
      (∏ i ∈ Finset.range k, (Nat.card F ^ (2 * m - 2 * i) - 1)) /
        (∏ j ∈ Finset.Icc 1 k, (Nat.card F ^ j - 1)) := by
  rw [natCard_symplecticSelfOrthogonal_finrank_eq_isotropicSubspaceCount_of_field]
  have hpos := prod_Icc_pow_sub_one_pos (Finite.one_lt_card (α := F)) k
  exact Nat.eq_div_of_mul_eq_left hpos.ne'
    (isotropicSubspaceCount_mul_prod_sub_one (Nat.card F) m k)

end IsotropicEnumeration
end Papers.arxiv_2508_16344
end
