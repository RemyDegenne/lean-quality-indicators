@[expose] public section

namespace Papers.arxiv_2303_02539

open MeasureTheory Set

open scoped Function

scoped instance instMeasurableSpaceTropProjTorus (e : ℕ) : MeasurableSpace (TropProjTorus e) :=
  borel (TropProjTorus e)

scoped instance instBorelSpaceTropProjTorus (e : ℕ) : BorelSpace (TropProjTorus e) := ⟨rfl⟩

theorem tropMeasure_def (d : ℕ) :
    tropMeasure d = Measure.map (chartContinuousLinearEquiv d).symm volume := rfl

end Papers.arxiv_2303_02539
end
