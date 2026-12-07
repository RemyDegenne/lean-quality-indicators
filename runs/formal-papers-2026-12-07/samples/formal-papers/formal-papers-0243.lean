@[expose] public section

namespace ModularLaplacian

theorem evolve_diagNeumann_pointSeed_three_ne_five (s : ℕ) :
    evolve diagNeumannMask (periodicInsertSchedule 3 s) pointSeed 3 ≠
      evolve diagNeumannMask (periodicInsertSchedule 5 s) pointSeed 3 := by
  intro heq
  have hcongr := congrFun heq (1, 1)
  rw [evolve_periodicInsertSchedule_three_eq, evolve_periodicInsertSchedule_three_eq] at hcongr
  revert hcongr
  decide

end ModularLaplacian
end
