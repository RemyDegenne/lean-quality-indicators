public section

namespace Papers.arxiv_2110_07915

open scoped TensorProduct Polynomial

universe u v w

section PurelyInseparableUnits

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]

@[simp, grind =]
theorem powerClassMap_unitsPowerClassQuotientEquiv {d : ℕ} (hd : 0 < d)
    (hchar : ringChar k = 0 ∨ (ringChar k).Coprime d) (y : TauCeti.powerClassQuotient Kˣ d) :
    TauCeti.powerClassMap d (Units.map (algebraMap k K : k →* K))
      (unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar y) = y := by
  exact (unitsPowerClassQuotientEquiv (k := k) (K := K) hd hchar).symm_apply_apply y

end PurelyInseparableUnits
end Papers.arxiv_2110_07915
end
