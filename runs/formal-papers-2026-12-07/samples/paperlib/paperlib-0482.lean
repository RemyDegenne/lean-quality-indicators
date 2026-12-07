public section

open UniqueFactorizationMonoid

open TauCeti (AbcConjecture abcConjecture_iff)

namespace DiophantineQuality

theorem ramaekersTuples_subset_strongNConjectureTuples (n : ℕ) :
    ramaekersTuples n ⊆ strongNConjectureTuples n :=
  fun _ ⟨hsum, _, hpc⟩ ↦ ⟨hsum, hpc⟩

end DiophantineQuality
end
