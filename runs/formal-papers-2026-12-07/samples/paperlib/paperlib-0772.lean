public section

noncomputable section

open Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace Set Topology

open scoped NNReal ENNReal

namespace NumberField.AdelicTheta.Sec243

section ClassGroupSplitting

variable {K : Type*} [Field K] [NumberField K] {S : Finset (HeightOneSpectrum (𝓞 K))}

@[simp]
theorem sLocalClassNormOneProdEquiv_symm_apply (p : SLocalNormOneClassGroup K S × ℝ≥0ˣ) :
    (sLocalClassNormOneProdEquiv K S).symm p =
      sLocalNormOneInclusion K S p.1 * sLocalClassNormSection K S p.2 := by rfl

end ClassGroupSplitting
end NumberField.AdelicTheta.Sec243
end
end
