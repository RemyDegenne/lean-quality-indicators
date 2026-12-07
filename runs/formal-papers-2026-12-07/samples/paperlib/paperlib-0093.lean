@[expose] public section

open IsDedekindDomain Polynomial UniqueFactorizationMonoid

open scoped BigOperators IntermediateField

namespace FunctionField

open TauCeti

section ZetaIdentity

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K] [Algebra (RatFunc Fq) K]
  [IsScalarTower Fq (RatFunc Fq) K]

theorem zetaPolynomial_eq_of_ramified_sq_eq
    (hq : ¬ 2 ∣ Nat.card Fq) {D : Fq[X]} (hD : Squarefree D) (hodd : Odd D.natDegree) {y : K}
    (hgen : (RatFunc Fq)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc Fq) K (algebraMap Fq[X] (RatFunc Fq) D)) :
    (TauCeti.zetaPolynomial Fq K).map (Int.castRingHom ℂ) = Polynomial.quadKroneckerLPoly D := by
  have hdeg : 0 < D.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
  have h := one_sub_quadInftyChar_mul_zetaPolynomial_eq_quadKroneckerLPoly hq hD hdeg hgen hy
  rwa [Polynomial.quadInftyChar_of_odd hodd, map_zero, zero_mul, sub_zero, one_mul] at h

end ZetaIdentity
end FunctionField
end
