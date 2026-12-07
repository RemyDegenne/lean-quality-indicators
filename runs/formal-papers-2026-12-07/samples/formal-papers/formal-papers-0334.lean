public section

open Asymptotics Filter MeasureTheory Metric Set Topology

open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr sum_range_succ)

open Real (exp)

section UniformBorelSummable

theorem isLocallyUniformlyBorelSummableDir_pi {N : ℕ} {θ : ℝ} {U : Set ℂ}
    {c : ℕ → ℂ → Fin N → ℂ} :
    IsLocallyUniformlyBorelSummableDir θ U c ↔
      ∀ i : Fin N, IsLocallyUniformlyBorelSummableDir θ U (fun n x ↦ c n x i) :=
  ⟨fun h i ↦ h.pi_coord i, fun h U₀ hU₀_open hU₀_cpt hU₀_sub ↦
    isUniformlyBorelSummableDir_pi.mpr fun i ↦ h i U₀ hU₀_open hU₀_cpt hU₀_sub⟩

end UniformBorelSummable
end Papers.arxiv_2201_04526
end
