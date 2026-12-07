public section

namespace AlgebraicTopology

section PairedReduction

@[simp]
lemma reduceColPair_fst {N : ℕ} {K : Type*} [Field K]
    (R V : Matrix (Fin N) (Fin N) K) (j : Fin N) :
    (reduceColPair R V j).1 = reduceCol R j := by
  rw [reduceColPair_def, reduceCol_def, reduceColPairFuel_fst]

end PairedReduction
end AlgebraicTopology
end
