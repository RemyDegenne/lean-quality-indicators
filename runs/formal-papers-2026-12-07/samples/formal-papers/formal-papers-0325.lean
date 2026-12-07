@[expose] public noncomputable section

open Complex Filter PeriodPair Set Topology WeierstrassCurve

namespace Papers.arxiv_2205_14767

@[simp, grind =]
theorem novikovTravModifiedVPlus_def (L : PeriodPair) (Wplus Wminus Z : ℂ) :
  novikovTravModifiedVPlus L Wplus Wminus Z = mchTravVtilde L Wplus Z + mchTravVtilde L Wminus Z :=
  rfl

end Papers.arxiv_2205_14767
end
