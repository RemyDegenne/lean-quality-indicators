public section

namespace PaperLib

namespace Ideal

section BooleanPolynomial

theorem boolSemiring_eq_zero_or_eq_one (b : SemidirectJoinSemiring PUnit) : b = 0 ∨ b = 1 := by
  rcases b with ⟨c, u⟩
  cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

end BooleanPolynomial
end Ideal
end PaperLib
end
