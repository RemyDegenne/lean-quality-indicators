@[expose] public section

open Finset Set

open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2206_02953

section Counterexample3

theorem ce3_lyapunov_zero (σ lam x : ℝ) :
    lyapunov (avgObj (ce3Obj σ)) lam (WithLp.toLp 2 (x, 0)) = x ^ 2 / 2 := by
  rw [lyapunov_apply, ce3_bestResponse, ce3_bestResponseMin]
  simp only [sub_zero, avgObj_apply, Fin.sum_univ_two, Fin.isValue, ce3Obj,
    ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, one_ne_zero]
  ring

end Counterexample3
end Papers.arxiv_2206_02953
end
