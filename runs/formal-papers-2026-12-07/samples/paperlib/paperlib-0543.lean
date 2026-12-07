public section

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

open _root_.TauCeti.AlgebraicGeometry.Scheme.Modules

open scoped Polynomial

namespace PaperLib

universe u

namespace AlgebraicGeometry

@[grind =]
theorem eval_zero_binomialHilbertPoly (n : ℕ) :
    (binomialHilbertPoly n).eval 0 = 1 := by
  simpa using eval_natCast_binomialHilbertPoly n 0

end AlgebraicGeometry
end PaperLib
end
end
