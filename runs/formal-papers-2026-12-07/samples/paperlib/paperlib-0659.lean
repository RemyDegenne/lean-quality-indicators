@[expose] public section

section BoundedDegreeGroupPolynomials

open scoped fwdDiff

namespace GroupPolynomial

variable {Y Y₁ G : Type*} [AddCommMonoid Y] [AddCommMonoid Y₁] [AddCommGroup G]

theorem groupPolynomialDegree_smul_le {R : Type*} [Monoid R] [DistribMulAction R G]
    (r : R) {ψ : Y → G} (hψ : IsGroupPolynomial ψ) :
    groupPolynomialDegree (r • ψ) ≤ groupPolynomialDegree ψ :=
  (hψ.isGroupPolynomialOfDegLe_degree.smul r).groupPolynomialDegree_le

end GroupPolynomial
end BoundedDegreeGroupPolynomials
end
