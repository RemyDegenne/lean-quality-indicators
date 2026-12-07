public section

namespace Papers.arxiv_0909_0361

open Matrix

section ExtendedSeeds

variable {M I : Type*}

section SeedOps

variable [Fintype I] [DecidableEq M] [DecidableEq I] {row : M ↪ I} {F : Type*} [Field F]

theorem ExtendedSeed.clusterGenerators_def (s₀ : ExtendedSeed row F) :
    s₀.clusterGenerators = {z | ∃ (w : List M) (i : I), (s₀.mutateWord w).x i = z} ∪
      {z | ∃ j ∉ Set.range row, (s₀.x j)⁻¹ = z} := by rfl

end SeedOps
end ExtendedSeeds
end Papers.arxiv_0909_0361
end
