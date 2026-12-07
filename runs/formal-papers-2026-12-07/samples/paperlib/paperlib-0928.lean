public section

namespace Real

theorem IsRatSqrt.conj_eq_of_eq {d : ℕ} (hd : ¬ IsSquare d) {x : ℝ} (hx : IsRatSqrt d x)
    {a b : ℚ} (h : x = (a : ℝ) + (b : ℝ) * √(d : ℝ)) :
    hx.conj = (a : ℝ) - (b : ℝ) * √(d : ℝ) := by
  rw [IsRatSqrt.conj, hx.ratPart_eq_of_eq hd h, hx.sqrtPart_eq_of_eq hd h]

end Real
end
