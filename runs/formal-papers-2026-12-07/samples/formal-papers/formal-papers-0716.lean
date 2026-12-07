public section

namespace Papers.arxiv_2606_11650

open MeasureTheory TopologicalSpace SobolevDiv FiniteElement Matrix

open scoped InnerProductSpace

section CoarseZeroForms

variable {d N₀ : ℕ} {Cell IntEdge BdryEdge : Type*}

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))}

theorem sum_coarseZeroForm_eq_unit [Fintype Cell]
    {W : Matrix (Fin N₀) Cell ℝ} (hW : IsPoUWeightMatrix W)
    {φ0 : Cell → DomainL2 Ω} {oneΩ : DomainL2 Ω} (hφ : ∑ a : Cell, φ0 a = oneΩ) :
    ∑ i : Fin N₀, coarseZeroForm W φ0 i = oneΩ :=
  (sum_coarseZeroForm_eq hW φ0).trans hφ

end CoarseZeroForms
end Papers.arxiv_2606_11650
end
