public section

open MeasureTheory Set Filter ProbabilityTheory

open scoped ENNReal Topology

namespace Papers.arxiv_2206_06901

local notation:max "PhaseSpace[" d "]" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

section CHMCAcceptanceAndApproxDet

@[simp, grind =]
theorem chmcAcceptRate_of_apply_eq_zero {Z : Type*} (Ψ : Z → Z) {π : Z → ℝ} (J : Z → ℝ)
    {z : Z} (hπ : π z = 0) : chmcAcceptRate Ψ π J z = 0 := by simp [chmcAcceptRate, hπ]

end CHMCAcceptanceAndApproxDet
end Papers.arxiv_2206_06901
end
