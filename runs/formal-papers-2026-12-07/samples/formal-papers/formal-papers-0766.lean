namespace Papers.arxiv_2603_10728

open Polynomial

open scoped Polynomial

public section

namespace ChebyshevShift

section DiscrepancyOne

theorem erratum_W₁Literal_counterexample_one :
    W₁Literal ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1) ≠
      shift ℤ (-1) (W₀ ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1)) := by
  intro h
  have hc := congrArg (fun g : ChebyshevShift ℤ ↦ g.toFinsupp 0) h
  have h10 : ti ℤ 1 * ti ℤ 0 = ti ℤ (-1) + ti ℤ 1 := by
    rw [← chebyshevS_smul_eq_ti_mul, Polynomial.Chebyshev.S_one, X_smul_ti]
    simp [sub_eq_add_neg]
  have hlhs : W₁Literal ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1) =
      ti ℤ 1 + (ti ℤ (-1) + ti ℤ 1) - ti ℤ 0 := by
    rw [W₁Literal_def, shift_ti, show (1 : ℤ) + -1 = 0 by omega, ti_zero_mul, ti_zero_mul,
      h10, add_mul, ti_neg_one_mul, ti_zero_mul, zero_add, h10]
  have hrhs : shift ℤ (-1) (W₀ ℤ (ti ℤ 1) (ti ℤ 0) (ti ℤ 1)) = ti ℤ 1 := by
    rw [W₀_ti, ti_zero_mul, shift_ti, show (1 : ℤ) + 1 + -1 = 1 by omega]
  rw [hlhs, hrhs] at hc
  simp [toFinsupp_ti] at hc

end DiscrepancyOne
end ChebyshevShift
end
end Papers.arxiv_2603_10728
