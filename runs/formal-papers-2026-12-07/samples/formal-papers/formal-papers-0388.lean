public section

noncomputable section

open Filter MeasureTheory Set Topology

open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

section ProjectedLpRegularity

theorem memLp_solProjC0Bound_linear_of_hasExponentialKernelMoments
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    (P : PhaseSpace D c →L[ℝ] PhaseSpace D c)
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hw_strong : IsStrongRandomVariable μw w) (hw_exp : HasExponentialKernelMoments μw w p)
    (hg : MemLp g p μg) (hv : MemLp v p μv) :
    MemLp (solProjC0Bound .linear c P w f g v) p (eventMeasure .linear μw μf μg μv) := by
  have hgκ : MemLp (κgn P g) p μg := memLp_κgn P hg
  have hvκ : MemLp (κvn P v) p μv := memLp_κvn P hv
  have hgv : MemLp (fun z : Ωg × Ωv ↦ κvn P v z.2 + κgn P g z.1 * T) p (μg.prod μv) :=
    (hvκ.comp_measurePreserving measurePreserving_snd).add
      ((hgκ.comp_measurePreserving measurePreserving_fst).mul_const T)
  have hprod := memLp_mul_prod_of_memLp
    (memLp_exp_κwn_mul_of_hasExponentialKernelMoments P hw_strong hw_exp hT.le) hgv
  have heq : (fun z : Ωw × (Ωg × Ωv) ↦
      Real.exp (κwn P w z.1 * T) * (κvn P v z.2.2 + κgn P g z.2.1 * T)) =
      solProjC0Bound .linear c P w f g v := by
    ext ω; rw [solProjC0Bound_linear, mul_comm]; rfl
  rwa [← heq]

end ProjectedLpRegularity
end Papers.arxiv_2505_16343
end
end
