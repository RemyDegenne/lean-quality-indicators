public section

namespace PaperLib.HahnSeries

open _root_.HahnSeries

theorem coeff_zero_irregPolyEulerDeriv (Q : IrregPoly) :
    (irregPolyEulerDeriv Q).coeff 0 = 0 := by
  simp

end PaperLib.HahnSeries
end
