public section

open scoped Matrix

namespace Matrix

section LinearizingLMI

theorem mulVec_injective_of_posDef_add_transpose_sub {n : Type*} [Fintype n]
    {S G : Matrix n n ℝ} (hS : S.PosDef) (hSub : (Gᵀ + G - S).PosDef) :
    Function.Injective G.mulVec := by
  have hAdd : (Gᵀ + G).PosDef := posDef_add_transpose_of_posDef_sub hS hSub
  intro x y hxy
  have hdiff : G *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
  by_contra hne
  have hpos := hAdd.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have htr : (x - y) ⬝ᵥ (Gᵀ *ᵥ (x - y)) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hdiff, zero_dotProduct]
  rw [star_trivial, add_mulVec, dotProduct_add, htr, hdiff, dotProduct_zero, add_zero] at hpos
  exact lt_irrefl 0 hpos

end LinearizingLMI
end Matrix
end
