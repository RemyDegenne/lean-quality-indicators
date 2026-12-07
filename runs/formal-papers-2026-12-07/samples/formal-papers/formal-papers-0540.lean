@[expose] public section

noncomputable section

open Filter

namespace MvPowerSeries

@[simp, grind =]
theorem coeff_commGerritzenCofactor (K : Type*) [Semiring K] (d : Fin 2 →₀ ℕ) :
    coeff d (commGerritzenCofactor K) =
      by classical
        exact if ∃ n : ℕ, d = (2 * n) • Finsupp.single (0 : Fin 2) 1 then 1 else 0 :=
  rfl

end MvPowerSeries
end
end
