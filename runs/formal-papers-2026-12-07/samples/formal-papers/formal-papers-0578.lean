@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_02214

open MeasureTheory TopologicalSpace Filter Set Function

open scoped ENNReal NNReal Topology

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
  {Ω : TopologicalSpace.Opens E} {K : ℕ}

theorem tendsto_fidelityInf_of_tendsto_L1 (hΩ : volume (Ω : Set E) ≠ ⊤)
    (φ : FeatureMaps E Ω K) {u : ℕ → Fin K → TauCeti.BV volume Ω}
    {u₀ : Fin K → TauCeti.BV volume Ω}
    (hu : ∀ n : ℕ, u n ∈ admissibleSet Ω K)
    (htend : ∀ k : Fin K, Tendsto (fun n ↦ (u n k).toL1) atTop (𝓝 (u₀ k).toL1)) :
    Tendsto (fun n ↦ fidelityInf Ω φ (u n)) atTop (𝓝 (fidelityInf Ω φ u₀)) := by
  have hu₀ : u₀ ∈ admissibleSet Ω K :=
    mem_admissibleSet_of_tendsto_L1 (Eventually.of_forall hu) htend
  have hsum : Tendsto
      (fun n ↦ ∑ k : Fin K, 4 * ‖φ k‖ ^ 2 * ‖(u n k).toL1 - (u₀ k).toL1‖) atTop (𝓝 0) := by
    have h0 : (∑ _ : Fin K, (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine tendsto_finsetSum Finset.univ fun k _ => ?_
    simpa only [mul_zero] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (htend k)).const_mul (4 * ‖φ k‖ ^ 2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hsum
  rw [Real.norm_eq_abs]
  exact abs_fidelityInf_sub_le hΩ φ (hu n) hu₀

end Existence
end Papers.arxiv_2302_02214
end
end
