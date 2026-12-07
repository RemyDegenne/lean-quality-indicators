open scoped Polynomial

public section

namespace PaperLib.AddValuation

open _root_.AddValuation (toValuation mem_supp_iff top_iff ne_top_iff)

open _root_.Polynomial (C X C_ne_zero C_1 monic_X monic_X_add_C natDegree_zero natDegree_C
  natDegree_C_mul natDegree_mul natDegree_pow natDegree_X natDegree_X_add_C
  natDegree_eq_zero_of_isUnit isUnit_iff_degree_eq_zero degree_eq_natDegree
  leadingCoeff_ne_zero smul_eq_C_mul hasseDeriv_eq_zero_of_lt_natDegree
  hasseDeriv_natDegree_eq_C hasseDeriv_mul)

open PaperLib.Polynomial (gaussTrailAddValuation supp_gaussTrailAddValuation)

section Level

variable {K : Type*} [Field K]

section DomainVal

variable {ν : AddValuation K[X] (WithTop ℝ)}

theorem hasseDeriv_val_ge_of_polyLevel_le (hν : ν.supp = ⊥) {f : K[X]} (hf : f ≠ 0) {c : ℝ}
    (hc : polyLevel ν f ≤ (c : WithBot ℝ)) (b : ℕ) :
    ((valReal ν f - (b : ℝ) * c : ℝ) : WithTop ℝ) ≤ ν (f.hasseDeriv b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [coe_valReal_of_ne_zero hν hf]
  · exact (hasseSlope_le_coe_iff hν hb hf c).mp ((le_polyLevel_of_pos ν hb).trans hc)

end DomainVal
end Level
end PaperLib.AddValuation
end
