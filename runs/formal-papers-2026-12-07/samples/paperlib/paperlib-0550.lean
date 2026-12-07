@[expose] public section

open Finset

open scoped Pointwise Combinatorics.Additive

namespace Finset

section RepCountCommMonoid

variable {α : Type*} [CommMonoid α] [DecidableEq α]

@[to_additive
]
theorem mulRepCount_mono {s : ℕ} {A B : Finset α} (hAB : A ⊆ B) (n : α) :
    mulRepCount s A n ≤ mulRepCount s B n :=
  card_le_card (filter_subset_filter _ fun _ ha ↦
    Fintype.mem_piFinset.mpr fun i ↦ hAB (Fintype.mem_piFinset.mp ha i))

end RepCountCommMonoid
end Finset
end
