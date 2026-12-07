public section

namespace Papers.arxiv_2605_12216

section ProjectiveSpace

variable {ι F : Type*} [Field F] [Fintype ι] [DecidableEq F]

theorem projectiveHammingAngle_int_metric_properties (p q r : Projectivization F (ι → F)) :
    ((projectiveHammingAngle p q : ℤ) = 0 ↔ p = q) ∧
      (projectiveHammingAngle p q : ℤ) = (projectiveHammingAngle q p : ℤ) ∧
      (projectiveHammingAngle p r : ℤ) ≤
        (projectiveHammingAngle p q : ℤ) + (projectiveHammingAngle q r : ℤ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [projectiveHammingAngle_eq_zero_iff]
  · exact mod_cast projectiveHammingAngle_comm p q
  · exact mod_cast projectiveHammingAngle_triangle p q r

end ProjectiveSpace
end Papers.arxiv_2605_12216
end
