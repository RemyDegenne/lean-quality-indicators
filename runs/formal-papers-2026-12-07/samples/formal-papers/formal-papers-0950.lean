public section

namespace Papers.arxiv_2607_05800

open Polynomial

section LengthTwoAlgebra

variable (p : ℕ) (f : ℤ[X])

variable [Fact p.Prime]

theorem mulP_neg (hf : f.Monic) (x : ResField p f) :
    mulP p f hf (-x) = -mulP p f hf x := by
  have h := mulP_residue p f hf (-liftRing p f hf x)
  rw [map_neg, residue_liftRing, mul_neg] at h
  exact h

end LengthTwoAlgebra
end Papers.arxiv_2607_05800
end
