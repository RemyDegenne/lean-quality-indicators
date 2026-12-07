@[expose] public section

open scoped BigOperators

namespace DifferenceRing

open PaperLib (SkewPowerSeries SkewLaurentSeries)

namespace TaylorDiffOp

section RingStructure

variable {R : Type*} [Ring R] {σ : R ≃+* R}

@[simp, grind =]
theorem coeff_single (k n : ℤ) (c : R) :
    (single k c : TaylorDiffOp R σ).coeff n = if n = k then c else 0 := by
  classical
  by_cases hn : n = k
  · subst hn; simp
  · have hm : Multiplicative.ofAdd n ≠ Multiplicative.ofAdd k :=
      fun h ↦ hn (Multiplicative.ofAdd.injective h)
    simp [hn, hm]

end RingStructure
end TaylorDiffOp
end DifferenceRing
end
