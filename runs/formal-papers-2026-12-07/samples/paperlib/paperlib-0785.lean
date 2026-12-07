@[expose] public section

open scoped NNReal

namespace Metric

section StandardFamilies

namespace Diversity

variable {X Y : Type*}

theorem sSup_pair_le (δ : Diversity X) {A : Set X} (hA : A.Finite) (hAne : A.Nonempty) :
    sSup {r : ℝ | ∃ a ∈ A, ∃ b ∈ A, r = δ {a, b}} ≤ δ A := by
  rcases hAne with ⟨a₀, ha₀⟩
  refine csSup_le ⟨δ {a₀, a₀}, a₀, ha₀, a₀, ha₀, rfl⟩ ?_
  rintro r ⟨a, ha, b, hb, rfl⟩; exact δ.mono (Set.pair_subset ha hb) hA

end Diversity
end StandardFamilies
end Metric
end
