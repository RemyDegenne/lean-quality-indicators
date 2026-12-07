public section

noncomputable section

open Finset

open scoped PowerSeries

namespace Asymptotics

section PowerSeriesCalculus

theorem logOneAddSeries_def (𝕜 : Type*) [Field 𝕜] :
    logOneAddSeries 𝕜 =
      PowerSeries.mk fun n ↦ if n = 0 then 0 else (-1 : 𝕜) ^ (n - 1) / (n : 𝕜) := by
  rfl

end PowerSeriesCalculus
end Asymptotics
end
end
