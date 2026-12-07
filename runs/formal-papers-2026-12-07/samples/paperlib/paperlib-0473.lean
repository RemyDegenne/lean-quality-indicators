public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set

open scoped Topology ENNReal Finset

namespace PaperLib.ProbabilityTheory

open Combinatorics

section EdwardsPolymer

theorem edwardsFreeEnergy_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (L : ℕ → Ω → ℝ) (β : ℝ) : edwardsFreeEnergy P L β = limUnder atTop
      (fun n : ℕ ↦ -(1 / (n : ℝ)) * Real.log (edwardsPartitionFn P (L n) β)) := by rfl

end EdwardsPolymer
end PaperLib.ProbabilityTheory
end
end
