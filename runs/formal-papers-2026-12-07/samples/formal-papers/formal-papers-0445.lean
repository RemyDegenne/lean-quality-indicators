public section

namespace Papers.arxiv_2410_15460

open scoped Matrix BigOperators ENNReal

open Matrix MeasureTheory

section CovarianceAndEigenScore

theorem isHermitian_centeringMatrix (d : ℕ) : (centeringMatrix d).IsHermitian :=
  isSymm_centeringMatrix d

end CovarianceAndEigenScore
end Papers.arxiv_2410_15460
end
