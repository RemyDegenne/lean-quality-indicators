public section

namespace Papers.arxiv_2110_05374

open MeasureTheory ProbabilityTheory SimpleGraph

open scoped ENNReal NNReal ProbabilityTheory

section Core

variable {V Ω₀ : Type*} [Fintype V] [MeasurableSpace Ω₀] {α : V → Type*}
  [∀ v, MeasurableSpace (α v)] [∀ v, StandardBorelSpace (α v)]

theorem mgf_le_of_isForestDecomposable {G : SimpleGraph V} {X : ∀ v, Ω₀ → α v} {μ : Measure Ω₀}
    [IsProbabilityMeasure μ] (hdep : IsStrongDependencyGraph G X μ) {f : (∀ v, α v) → ℝ}
    {c : V → ℝ} (hf_dec : IsForestDecomposable G f c) (s : ℝ) :
    ∫ ω, Real.exp (s * (f (fun v ↦ X v ω) - ∫ ω', f (fun v ↦ X v ω') ∂μ)) ∂μ ≤
      Real.exp (s ^ 2 / 8 * forestDecompConst G c) := by
  obtain ⟨w₀, hw₀, hweq⟩ := exists_isFractionalForestCover_eq_forestDecompConst G c
  simpa only [hweq] using mgf_le_of_isForestDecomposable_cover hdep hf_dec hw₀ s

end Core
end Papers.arxiv_2110_05374
end
