public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_00923

theorem hasDerivAt_abarCDFReal {a σ y : ℝ} (hσ : 0 < σ) (hy : 0 < y) :
    HasDerivAt (abarCDFReal a σ) (abarPDFReal a σ y) y := by
  have hd := hasDerivAt_abarCDFRaw (a := a) hσ y
  have hval :
      (if a = 0 then
        √(2 / π) * (y ^ 2 / σ ^ 3) * exp (-y ^ 2 / (2 * σ ^ 2))
      else
        y / (√(2 * π) * σ * a) *
          (exp (-(y - a) ^ 2 / (2 * σ ^ 2)) - exp (-(y + a) ^ 2 / (2 * σ ^ 2)))) =
        abarPDFReal a σ y := by
    simp [abarPDFReal_def, hσ, hy.le]
  rw [hval] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with t ht
  exact (abarCDFRaw_eq_abarCDFReal hσ ht.le).symm

end Papers.arxiv_2212_00923
end
end
