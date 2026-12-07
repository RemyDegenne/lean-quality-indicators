public section

namespace Matrix

section ExtendedSkewSymm

theorem IsSkewSymm.isSymm_iff_eq_zero {n R : Type*} [Ring R]
    (h2 : IsSMulRegular R (2 : R)) {A : Matrix n n R} (hA : A.IsSkewSymm) :
    A.IsSymm ↔ A = 0 := by
  refine ⟨fun hS ↦ ?_, fun h0 ↦ h0 ▸ isSymm_zero⟩
  ext i j
  have h : A i j = -A i j := by
    calc A i j = Aᵀ i j := (congrFun (congrFun hS.eq i) j).symm
      _ = (-A) i j := congrFun (congrFun hA.transpose_eq i) j
      _ = -A i j := rfl
  apply h2
  change (2 : R) * A i j = (2 : R) * 0
  rw [mul_zero, two_mul]
  nth_rw 2 [h]
  exact add_neg_cancel (A i j)

end ExtendedSkewSymm
end Matrix
end
