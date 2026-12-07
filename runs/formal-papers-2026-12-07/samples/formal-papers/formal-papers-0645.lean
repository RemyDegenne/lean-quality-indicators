public section

namespace Papers.arxiv_2509_09385

open Complex Filter Metric Set Topology PaperLib.Complex

open scoped Interval Real

section ExtremalFour

theorem taylorCoeffZero_omegaFour_two : taylorCoeffZero omegaFour 2 = 1 / 4 := by
  have h := taylorCoeffZero_deriv_omegaFour 1; rw [taylorCoeffZero_deriv_eq] at h
  simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero, mul_one] at h
  linear_combination h / 2

end ExtremalFour
end Papers.arxiv_2509_09385
end
