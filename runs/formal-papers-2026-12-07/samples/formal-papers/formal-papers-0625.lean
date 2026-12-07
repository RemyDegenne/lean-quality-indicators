public section

namespace Papers.arxiv_2110_05374

open SimpleGraph

section FringeAndPartitions

variable {V : Type*} [Fintype V]

theorem strictPrefixFinset_def {n : ℕ} (i : Fin n) : strictPrefixFinset i = Finset.Iio i := by rfl

end FringeAndPartitions
end Papers.arxiv_2110_05374
end
