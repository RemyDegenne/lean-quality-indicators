public section

namespace PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr

open scoped nonZeroDivisors

section ValuationAndIdeals

variable {R : Type*} [CommRing R] [StarRing R]

section DvrValuation

variable [IsDomain R] [IsDiscreteValuationRing R]

@[scoped simp]
theorem addVal_star (x : R) :
    IsDiscreteValuationRing.addVal R (star x) = IsDiscreteValuationRing.addVal R x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [star_zero]
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    let v : Rˣ := Units.map (starRingEnd R).toMonoidHom u
    have hstar : star ((u : R) * ϖ ^ n) = (v : R) * (star ϖ) ^ n := by
      rw [star_mul, star_pow, mul_comm]
      rfl
    rw [hstar, IsDiscreteValuationRing.addVal_def' v (irreducible_star_iff.mpr hϖ) n,
      IsDiscreteValuationRing.addVal_def' u hϖ n]

end DvrValuation
end ValuationAndIdeals
end PaperLib.NumberTheory.HermitianLattices.InvolutiveDvr
end
