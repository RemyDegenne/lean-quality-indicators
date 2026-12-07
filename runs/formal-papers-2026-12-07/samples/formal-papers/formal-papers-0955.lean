public section

open SimpleGraph

open scoped Cardinal

universe u

namespace Papers.arxiv_2108_00635

section DistinguishingNumber

theorem distinguishingNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    distinguishingNumber G ≤ Fintype.card V := by
  exact (distinguishingNumber_le_iff G).mpr (isDistinguishable_card G)

end DistinguishingNumber
end Papers.arxiv_2108_00635
end
