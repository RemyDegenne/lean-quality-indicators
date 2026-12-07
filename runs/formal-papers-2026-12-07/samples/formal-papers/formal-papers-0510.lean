public section

open Filter Function MeasureTheory Set intervalIntegral PaperLib

open scoped NNReal Topology

namespace Papers.arxiv_2109_10793

section SampledDataCocycle

theorem isAdmissibleControlOn_shiftedInput {m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ τ : ℝ} {k N : ℕ} (hτ : 0 ≤ τ) (hk : k < N)
    (hu : IsAdmissibleControlOn (Icc t₀ (timeGrid t₀ τ N)) U u) :
    IsAdmissibleControlOn (Icc 0 τ) U (shiftedInput u t₀ τ k) := by
  rw [isAdmissibleControlOn_iff] at hu ⊢
  refine ⟨memLp_shiftedInput hτ hk hu.1, ?_⟩
  have hsub := timeGrid_Icc_succ_subset (t₀ := t₀) hτ hk
  have hae_sub : ∀ᵐ t ∂(volume.restrict (Icc (timeGrid t₀ τ k) (timeGrid t₀ τ (k + 1)))),
      u t ∈ U :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hu.2
  exact (measurePreserving_add_timeGrid t₀ τ k).quasiMeasurePreserving.ae hae_sub

end SampledDataCocycle
end Papers.arxiv_2109_10793
end
