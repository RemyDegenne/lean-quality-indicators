public section

namespace Papers.arxiv_2503_08403

theorem isSmoothNat_mul {n a b : ℕ} (ha : IsSmoothNat n a) (hb : IsSmoothNat n b) :
    IsSmoothNat n (a * b) := by
  rcases ha with ⟨ea, rfl⟩
  rcases hb with ⟨eb, rfl⟩
  refine ⟨fun i => ea i + eb i, ?_⟩
  simp [pow_add, Finset.prod_mul_distrib]

end Papers.arxiv_2503_08403
end
