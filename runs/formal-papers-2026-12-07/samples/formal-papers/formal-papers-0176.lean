@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_18709

section RepairedAlg2

theorem measurable_alg2RepEpochStart {Ω : Type*} [MeasurableSpace Ω]
    {T : ℕ} {xBar h b δ : ℝ} (hxBar : 0 ≤ xBar) (hhb : 0 ≤ h + b)
    {D : ℕ → Ω → ℝ} (hD : ∀ k < T, Measurable (D k)) {t : ℕ} (ht : t < T) :
    Measurable (fun ω ↦ alg2RepEpochStart T xBar h b δ (fun k ↦ D k ω) t) :=
  (measurable_alg2RepEpochStart_and_decision hxBar hhb hD t ht).1

end RepairedAlg2
end Papers.arxiv_2509_18709
end
end
