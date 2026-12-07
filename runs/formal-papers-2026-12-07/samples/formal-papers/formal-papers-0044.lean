public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter Asymptotics Set

open scoped Topology InnerProductSpace NNReal

section PhaseSpace

variable {V_osc V_free : Type*} [NormedAddCommGroup V_osc] [InnerProductSpace ℝ V_osc]
  [NormedAddCommGroup V_free] [InnerProductSpace ℝ V_free]

local notation "P" => OscFreePhase V_osc V_free

omit [InnerProductSpace ℝ V_osc] [InnerProductSpace ℝ V_free] in
theorem oscFreeH0_def : (oscFreeH0 (V_osc := V_osc) (V_free := V_free)) = oscHam + freeHam := by
  rfl

end PhaseSpace
end Papers.arxiv_2504_20576
end
end
