@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory

open scoped ENNReal NNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2406_01959

section FiltrationAndRegularity

theorem svrgStorm_memLp {Ω H : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n q : ℕ} (hn : 0 < n) {L M α β : ℝ} {f : Fin n → H → ℝ} {gradf : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (gradf i))
    (hM : 0 ≤ M) (hα : 0 < α) (x₀ : H) (idx : ℕ → Ω → Fin n)
    (hidx_meas : ∀ t, Measurable (idx t)) (t : ℕ) :
    MemLp (fun ω ↦ svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t) 2 P ∧
      MemLp (fun ω ↦ svrgStormV gradf q M α β x₀ (fun k ↦ idx k ω) t) 2 P ∧
      MemLp (fun ω ↦ svrgStormErr gradf q M α β x₀ (fun k ↦ idx k ω) t) 2 P := by
  let ℱ := svrgFiltration idx hidx_meas
  have had := svrgStorm_adapted (M := M) (α := α) (β := β) (q := q) hsmooth x₀ idx hidx_meas
  have hbd := svrgStorm_norm_bounded (q := q) hn hsmooth hM hα (β := β) x₀ idx
  obtain ⟨Cx, _, hCx⟩ := (hbd t).1; obtain ⟨Cv, _, hCv⟩ := (hbd t).2
  have hx_sm := (had t).1.mono (ℱ.le t); have hv_sm := (had t).2.1.mono (ℱ.le t)
  have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hFx_L2 : MemLp (fun ω ↦ TauCeti.finiteSumGrad gradf
      (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t)) 2 P :=
    MemLp.of_bound (hFsmooth.continuous_grad.comp_stronglyMeasurable hx_sm).aestronglyMeasurable
      (‖TauCeti.finiteSumGrad gradf 0‖ + L * Cx) (Eventually.of_forall fun ω ↦ by
        have h1 := norm_le_insert' (TauCeti.finiteSumGrad gradf
          (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t)) (TauCeti.finiteSumGrad gradf 0)
        have h2 := hFsmooth.lipschitz (svrgStormX gradf q M α β x₀ (fun k ↦ idx k ω) t) 0
        rw [sub_zero] at h2; linarith [mul_le_mul_of_nonneg_left (hCx ω) hFsmooth.nonneg])
  exact ⟨MemLp.of_bound hx_sm.aestronglyMeasurable Cx (Eventually.of_forall hCx),
    MemLp.of_bound hv_sm.aestronglyMeasurable Cv (Eventually.of_forall hCv),
    hFx_L2.sub (MemLp.of_bound hv_sm.aestronglyMeasurable Cv (Eventually.of_forall hCv))⟩

end FiltrationAndRegularity
end Papers.arxiv_2406_01959
end
end
