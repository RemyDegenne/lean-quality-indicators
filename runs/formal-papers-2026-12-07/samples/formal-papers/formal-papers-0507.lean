@[expose] public section

namespace Papers.arxiv_2402_12514

universe u

namespace DPAlgebra

variable {A : Type u} [DPAlgebra A]

@[simp, grind =]
theorem dneg_dneg_dneg (a : A) : dneg (dneg (dneg a)) = dneg a :=
  le_antisymm (dneg_dneg_le (dneg a)) (dneg_antitone (dneg_dneg_le a))

end DPAlgebra
end Papers.arxiv_2402_12514
end
