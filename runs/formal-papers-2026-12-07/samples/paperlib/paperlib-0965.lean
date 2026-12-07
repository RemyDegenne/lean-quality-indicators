@[expose] public section

open scoped Matrix

namespace Matrix

section Definitions

variable {n : Type*}

lemma strohFamilyR_add_pi_div_two {X Y : Matrix n n ℝ} (Z : Matrix n n ℝ)
    (hX : X.IsSymm) (hY : Y.IsSymm) (θ : ℝ) :
    strohFamilyR X Y Z (θ + Real.pi / 2) = -(strohFamilyR X Y Z θ)ᵀ := by
  rw [strohFamilyR, strohFamilyR, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  simp only [transpose_sub, transpose_add, transpose_smul, transpose_transpose, hX.eq, hY.eq,
    neg_sq, mul_neg, neg_smul, sub_neg_eq_add, neg_sub, smul_sub,
    mul_comm (Real.cos θ) (Real.sin θ)]
  abel

end Definitions
end Matrix
end
