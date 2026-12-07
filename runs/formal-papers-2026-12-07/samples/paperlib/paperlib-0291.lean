public section

open Filter MeasureTheory Metric Set Topology

open scoped Interval

namespace Complex

theorem logOneSubDivZ_def :
    logOneSubDivZ = dslope (fun w ↦ Complex.log (1 - w)) 0 := by funext z; rw [logOneSubDivZ]

end Complex
end
