public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set TopologicalSpace

open scoped ContDiff ENNReal Gradient InnerProductSpace Laplacian Matrix Topology

namespace Papers.arxiv_2112_01091

section MacroscopicMedium

section MediumAPI

variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (kappa : EuclideanSpace ℝ (Fin d) → ℝ)

theorem freeEnergySecondDeriv_zeroRangeMedium {Ξ f : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Ξ r) r) {r : ℝ} (hr : r ∈ Set.Ioi (0 : ℝ)) :
    freeEnergySecondDeriv (zeroRangeMedium Ω kappa Ξ f) r = deriv Ξ r := by
  rw [freeEnergySecondDeriv_def, zeroRangeMedium_def]
  exact (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs ↦ (hf s hs).deriv).deriv_eq

end MediumAPI
end MacroscopicMedium
end Papers.arxiv_2112_01091
end
end
