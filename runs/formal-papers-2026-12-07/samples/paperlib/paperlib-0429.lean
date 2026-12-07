@[expose] public section

section WitnessMachines

@[simp, grind =]
theorem finitaryWriteUnaryTM_unaryScore (n : ℕ) :
    (finitaryWriteUnaryTM n).unaryScore = n :=
  FinitaryTM.unaryScore_eq_of_haltsInStepsOnBlank_unaryTape
    (finitaryWriteUnaryTM_haltsInStepsOnBlank n) (by simp)

end WitnessMachines
end
