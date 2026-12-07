@[expose] public section

open Complex Real MeasureTheory Filter Topology Set

open scoped Interval

namespace Papers.arxiv_2212_01411

namespace RiemannZeta

open _root_.RiemannZeta

lemma zeroPairRe_eq_formula (u t : ℝ) (i : Complex.ZetaZeroIdx) :
    let β := (Complex.zetaZeroVal i).re; let γ := (Complex.zetaZeroVal i).im
    zeroPairRe ((u : ℂ) + (t : ℂ) * I) i =
      (u - β) / ((u - β) ^ 2 + (t - γ) ^ 2) +
        (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t - γ) ^ 2) := by
  intro β γ
  have h1 : (((u : ℂ) + (t : ℂ) * I - Complex.zetaZeroVal i)⁻¹).re =
      (u - β) / ((u - β) ^ 2 + (t - γ) ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    rw [show ((u : ℂ) + (t : ℂ) * I - Complex.zetaZeroVal i).re = u - β by simp [β],
      show ((u : ℂ) + (t : ℂ) * I - Complex.zetaZeroVal i).im = t - γ by simp [γ], sq, sq]
  have h2 : (((u : ℂ) + (t : ℂ) * I - (1 - starRingEnd ℂ (Complex.zetaZeroVal i)))⁻¹).re =
      (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t - γ) ^ 2) := by
    rw [Complex.inv_re, Complex.normSq_apply]
    rw [show ((u : ℂ) + (t : ℂ) * I - (1 - starRingEnd ℂ (Complex.zetaZeroVal i))).re =
        u - (1 - β) by simp [β],
      show ((u : ℂ) + (t : ℂ) * I - (1 - starRingEnd ℂ (Complex.zetaZeroVal i))).im =
        t - γ by simp [γ], sq, sq]
  exact congrArg₂ (· + ·) h1 h2

end RiemannZeta
end Papers.arxiv_2212_01411
end
