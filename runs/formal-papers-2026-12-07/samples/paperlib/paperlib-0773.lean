@[expose] public section

open Finset Filter MeasureTheory Set Topology

open scoped ENNReal NNReal Matrix MatrixOrder InnerProductSpace

namespace ProbabilityTheory

section ExpWeightAndMixture

variable {Ω ι : Type*} [Fintype ι]

section GaussianMixture

variable [DecidableEq ι]

theorem measureReal_exists_selfNormDesignNormSq_ge_le {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {V : Matrix ι ι ℝ} (hV : V.PosDef) {X : ℕ → Ω → EuclideanSpace ℝ ι}
    {η : ℕ → Ω → ℝ} {σ δ : ℝ} (hX : StronglyAdapted ℱ X)
    (hη : IsCondSubgaussian ℱ P η σ) (hσ : 0 < σ) (hδ : 0 < δ) :
    P.real {ω | ∃ n : ℕ,
      2 * σ ^ 2 * Real.log (Real.sqrt ((selfNormDesignMatrix V X n ω).det / V.det) / δ) ≤
        selfNormDesignNormSq (selfNormDesignMatrix V X n ω) (selfNormWeightedSum X η n ω)} ≤ δ := by
  have hville := (supermartingale_selfNormExpMixture hV hX hη hσ).measureReal_exists_ge_le
    (fun n ↦ ae_of_all _ (selfNormExpMixture_nonneg V X η σ n)) (one_div_pos.mpr hδ)
  have h0 : ∫ ω, selfNormExpMixture V X η σ 0 ω ∂P = 1 := by
    simp_rw [selfNormExpMixture_zero hV]; simp
  rw [h0, one_div_one_div] at hville
  refine (measureReal_mono fun ω hω ↦ ?_).trans hville; obtain ⟨n, hn⟩ := hω
  exact ⟨n, (selfNorm_threshold_le_iff_inv_le_mixture hV X η hσ hδ n ω).mp hn⟩

end GaussianMixture
end ExpWeightAndMixture
end ProbabilityTheory
end
