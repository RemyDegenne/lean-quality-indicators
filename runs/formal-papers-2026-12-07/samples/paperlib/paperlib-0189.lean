@[expose] public section

open Polynomial

namespace SiegelShidlovsky

theorem isSiegelShidlovskySolution_sub_one_mul_exp :
    IsSiegelShidlovskySolution (Polynomial.X - 1) (Matrix.of fun _ _ ↦ Polynomial.X) 0
      ![fun z : ℂ ↦ (z - 1) * Complex.exp z] := by
  refine ⟨?_, fun i ↦ by fin_cases i; exact isSiegelEFunction_sub_one_mul_exp,
    satisfiesClearedLinearDiffEq_sub_one_mul_exp, isAlgIndepOverRatFunc_sub_one_mul_exp⟩
  intro h
  have h0 := congr_arg (Polynomial.eval 0) h
  simp at h0

end SiegelShidlovsky
end
