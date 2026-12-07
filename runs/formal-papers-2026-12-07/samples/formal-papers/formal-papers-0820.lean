public section

namespace Papers.arxiv_2509_01015

open Finset Polynomial

section ExampleP23Inv

theorem discY_P23Inv :
    discY P23Inv = -(X ^ 3) * (4 * X ^ 2 - X + 4) * (X ^ 2 + 6 * X + 1) ^ 2 := by
  have hq : toPolyY P23Inv =
      Polynomial.quarticPoly (X ^ 2 : ℤ[X]) (X ^ 2 + X) X (X + 1) 1 := by
    rw [toPolyY_P23Inv, Polynomial.quarticPoly_def, map_one]
  rw [discY_def, hq, discr_quarticPoly_of_ne_zero (by simp), Polynomial.quarticDisc_def]; ring

end ExampleP23Inv
end Papers.arxiv_2509_01015
end
