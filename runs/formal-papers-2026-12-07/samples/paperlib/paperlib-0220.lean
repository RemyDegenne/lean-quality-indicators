@[expose] public section

open Set Metric MeasureTheory

open scoped ENNReal InnerProductSpace

namespace MeasureTheory

section Conjecture

@[simp, grind =]
lemma kakeyaVolumeConjectureAt_iff {n : ℕ} :
    KakeyaVolumeConjectureAt n ↔
      ∀ ε : ℝ, 0 < ε → ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          ∀ 𝕋 : Finset (EuclideanTube n),
            (∀ T ∈ 𝕋, T.radius = δ ∧ T.length = 1) →
            (𝕋 : Set (EuclideanTube n)).Pairwise
              (fun T₁ T₂ ↦ δ ≤ Metric.dirSine T₁.dir T₂.dir) →
            c₀ * δ ^ (-((n : ℝ) - 1)) ≤ (𝕋.card : ℝ) →
            c * δ ^ ε ≤ volume.real (unionTubeSet 𝕋 EuclideanTube.toSet) := Iff.rfl

end Conjecture
end MeasureTheory
end
