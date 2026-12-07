@[expose] public section

namespace VppPlanning

section NonnegNsBounds

variable {G T : Type*} [Fintype G] [Fintype T] [DecidableEq T]

theorem aggNonnegNsOptVal_le_of_le (inst : VppInstance G T)
    {P Q : Finpartition (Finset.univ : Finset T)} (hPQ : P ≤ Q)
    (hDem : ∀ t : T, 0 ≤ inst.demand t) :
    aggNonnegNsOptVal inst Q ≤ aggNonnegNsOptVal inst P := by
  rw [aggNonnegNsOptVal_apply]
  refine le_csInf ((aggNonnegNsFeasibleSet_nonempty inst P hDem).image _) ?_
  rintro _ ⟨zHat, hz, rfl⟩
  rw [mem_aggNonnegNsFeasibleSet_iff] at hz
  rw [← aggObj_refineAggSchedule inst hPQ zHat]
  exact aggNonnegNsOptVal_le inst Q hDem (refineAggSchedule_isAggNonnegNsFeasible inst hPQ hz)

end NonnegNsBounds
end VppPlanning
end
