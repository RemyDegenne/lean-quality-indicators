public section

open Polynomial

open scoped ComplexOrder InnerProductSpace

namespace PaperLib.Matrix

open _root_.Matrix

section Elementary

variable {d 𝕜 : Type*} [Fintype d] [DecidableEq d] [RCLike 𝕜]

theorem PosSemidef.trace_pow_mul_pinch_pow_nonneg {A B : Matrix d d 𝕜} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (n m : ℕ) :
    0 ≤ (A ^ n * (pinch A B) ^ m).trace :=
  PosSemidef.trace_pow_mul_pow_nonneg hA (posSemidef_pinch A hB) n m

end Elementary
end PaperLib.Matrix
end
