public section

namespace Papers.arxiv_2312_13800

open Filter MeasureTheory ProbabilityTheory Set

open scoped ENNReal NNReal Topology

theorem rieszCapacity_pos_graphOn_of_diffKernelEnergyCapacity_pos {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    {T : Set ℝ} (hT : MeasurableSet T) (hT0 : T ⊆ Ici 0) {β : ℝ}
    (hcap : 0 < diffKernelEnergyCapacity (graphDiffKernel P X β) (graphOn f T)) :
    (∀ᵐ ω ∂P, 0 < rieszCapacity β (graphOn (fun t ↦ X t ω + f t) T)) ∧
      (∀ᵐ ω ∂P, ENNReal.ofReal β ≤ dimH (graphOn (fun t ↦ X t ω + f t) T)) := by
  obtain ⟨μ, hμAc, hE⟩ := diffKernelEnergyCapacity_pos_iff_exists_probabilityMeasure.mp hcap
  exact (lemma_converted_kernel_graph hX hf hT hT0 hμAc β).2 hE

end Papers.arxiv_2312_13800
end
