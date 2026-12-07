public section

open CategoryTheory Opposite

open scoped NumberField

namespace AlgebraicGeometry

section PointQuotients

@[simp, grind =]
theorem weightedSmul_one {n : ℕ} (a : Fin n → ℕ) {R : Type*} [CommRing R] (x : Fin n → R) :
    weightedSmul a 1 x = x := by
  ext i
  simp [weightedSmul]

end PointQuotients
end AlgebraicGeometry
end
