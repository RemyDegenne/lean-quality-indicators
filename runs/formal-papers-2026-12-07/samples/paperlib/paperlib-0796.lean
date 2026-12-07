@[expose] public section

namespace Matrix

section JordanPartition

theorem card_filter_jordanPartition_parts {n : ℕ} {F : Type*} [Field F]
    (A : Matrix (Fin n) (Fin n) F) (hA : IsNilpotent A) (k : ℕ) :
    ((A.jordanPartition hA).parts.filter (k < ·)).card = (A ^ k).rank - (A ^ (k + 1)).rank := by
  rw [card_filter_jordanPartition_parts_eq_finrank_ker]
  have h1 := finrank_range_pow_add_finrank_ker_pow A k
  have h2 := finrank_range_pow_add_finrank_ker_pow A (k + 1)
  have hle : (A ^ (k + 1)).rank ≤ (A ^ k).rank := by
    rw [pow_succ]; exact Matrix.rank_mul_le_left _ _
  omega

end JordanPartition
end Matrix
end
