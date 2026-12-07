@[expose] public section

namespace Papers.arxiv_2203_10516

open scoped Polynomial PowerSeries LaurentSeries

section Part1

theorem skewRefinedHalfSeries_cubic :
    PowerSeries.X ^ 2 * skewRefinedHalfSeries ^ 3 -
      PowerSeries.X * (2 - PowerSeries.X) * skewRefinedHalfSeries ^ 2 +
      (1 - PowerSeries.X ^ 2) * skewRefinedHalfSeries - 1 + PowerSeries.X + PowerSeries.X ^ 2 -
      PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 = 0 :=
  skewCubicSeries_cubic Polynomial.X

end Part1
end Papers.arxiv_2203_10516
end
