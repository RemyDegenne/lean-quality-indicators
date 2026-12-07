@[expose] public section

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

namespace MeasureTheory

open MvPolynomial

section FixedMeasure

variable {μ : Measure (ℝ × ℝ)} {Ω : Set (ℝ × ℝ)}

theorem bivPolyInner_add_right (hμ : IsPosDefBivMeasure μ Ω) (p q₁ q₂ : MvPolynomial (Fin 2) ℝ) :
    bivPolyInner μ Ω p (q₁ + q₂) = bivPolyInner μ Ω p q₁ + bivPolyInner μ Ω p q₂ := by
  rw [bivPolyInner_comm, bivPolyInner_add_left hμ, bivPolyInner_comm μ Ω q₁ p,
    bivPolyInner_comm μ Ω q₂ p]

end FixedMeasure
end MeasureTheory
end
