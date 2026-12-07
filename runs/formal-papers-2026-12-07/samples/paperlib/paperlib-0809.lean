public section

open scoped Polynomial

namespace PaperLib

section ReductionCriteria

open _root_.Polynomial

open PaperLib.Polynomial

namespace BelyiType

theorem hasGoodReduction_iff {T : BelyiType} (h : T.IsGenusZeroSingleCycle) (p : ℕ)
    [Fact p.Prime] :
    T.HasGoodReduction p ↔
      IsCoprime (T.belyiPMod p) (T.belyiQMod p) ∧ (T.belyiPMod p).natDegree = T.d := by
  rw [hasGoodReduction_def, reducedDegree_eq_natDegree_belyiPRed h p,
    ← EuclideanDomain.gcd_isUnit_iff, ← belyiGcdMod_def]
  have hdegP : (T.belyiGcdMod p).natDegree + (T.belyiPRed p).natDegree =
      (T.belyiPMod p).natDegree := by
    rw [← natDegree_mul (belyiGcdMod_ne_zero h p) (belyiPRed_ne_zero h p),
      belyiGcdMod_mul_belyiPRed h p]
  have hle := natDegree_belyiPMod_le h p
  constructor
  · intro hgood
    have hG0 : (T.belyiGcdMod p).natDegree = 0 := by omega
    have hPeq : (T.belyiPMod p).natDegree = T.d := by omega
    have hGunit : IsUnit (T.belyiGcdMod p) := by
      rw [eq_C_of_natDegree_eq_zero hG0, isUnit_C]
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ belyiGcdMod_ne_zero h p (by
        rw [eq_C_of_natDegree_eq_zero hG0, h0, C_0])
    exact ⟨hGunit, hPeq⟩
  · rintro ⟨hGunit, hPeq⟩
    have hG0 : (T.belyiGcdMod p).natDegree = 0 := natDegree_eq_zero_of_isUnit hGunit
    omega

end BelyiType
end ReductionCriteria
end PaperLib
end
