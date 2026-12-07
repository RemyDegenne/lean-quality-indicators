@[expose] public section

namespace AlgebraicGeometry

open Polynomial

open scoped Finset

section DualVirtualChernSeries

variable {R : Type*} [CommRing R]

theorem mul_prod_one_sub_X_dualVirtualChernSeries {n f : ℕ} (w : Fin n → R) (β : Fin f → R) :
    dualVirtualChernSeries w β * ∏ a : Fin n, (1 - PowerSeries.C (w a) * PowerSeries.X) =
      ∏ j : Fin f, (1 - PowerSeries.C (β j) * PowerSeries.X) := by
  rw [dualVirtualChernSeries_def, mul_assoc, ← Finset.prod_mul_distrib]
  simp [mul_comm (PowerSeries.mk _), one_sub_C_mul_X_mul_geomSeries]

end DualVirtualChernSeries
end AlgebraicGeometry
end
