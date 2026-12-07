public section

namespace Papers.arxiv_2404_03990

section PosNegPart

theorem mul_posPart (u : ℝ) : u * posPart u = (posPart u) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · simp [posPart_eq_zero hu]
  · simp [posPart_eq_self hu, sq]

end PosNegPart
end Papers.arxiv_2404_03990
end
