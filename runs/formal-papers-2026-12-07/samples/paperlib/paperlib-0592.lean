public section

noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace Set Topology

open scoped NNReal ENNReal

namespace NumberField.AdelicTheta.Sec243

section ClassGroupMeasure

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

section ClassGroupIntegrability

variable {E : Type*} [NormedAddCommGroup E]

theorem integrable_sLocalClassMeasure_iff_prod (F : SLocalIdeleClassGroup K S → E) :
    Integrable F (sLocalClassMeasure K S) ↔
      Integrable (fun p : SLocalNormOneClassGroup K S × ℝ≥0ˣ ↦
        F (sLocalNormOneInclusion K S p.1 * sLocalClassNormSection K S p.2))
        ((sLocalNormOneHaar K S).prod posRealHaar) := by
  rw [sLocalClassMeasure_eq_map_equiv]
  exact (sLocalClassSplitSymmMeasEquiv K S).measurableEmbedding.integrable_map_iff

end ClassGroupIntegrability
end ClassGroupMeasure
end NumberField.AdelicTheta.Sec243
end
end
