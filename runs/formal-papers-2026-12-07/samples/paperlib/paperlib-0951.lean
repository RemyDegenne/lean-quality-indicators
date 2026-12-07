public section

noncomputable section

universe u v w

open Filter Function Set Topology PaperLib

open scoped ZeroAtInfty BoundedContinuousFunction

namespace Topology.ZeroAtInftyStoneCechInterop

section BohrAlmostPeriodic

section NoncompactAndCompact

variable {G : Type u} {A : Type u} {E : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

theorem bohrPeriodic_inter_c0_set_eq_singleton_zero_noncompact [NoncompactSpace G]
    [NormedAddCommGroup E] :
    {f : C₀(G, E) | IsBohrAlmostPeriodic (f : G → E)} = {0} := by
  ext f
  refine ⟨fun hf ↦ bohrPeriodic_inter_c0_eq_zero_noncompact f hf, fun hf ↦ ?_⟩
  subst hf; exact isBohrAlmostPeriodic_zero

end NoncompactAndCompact
end BohrAlmostPeriodic
end Topology.ZeroAtInftyStoneCechInterop
end
end
