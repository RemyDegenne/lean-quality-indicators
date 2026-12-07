@[expose] public section

namespace FirstOrder.Arithmetic

section DiscreteOrderedSemiring

variable {M : Type*} [CommSemiring M] [LinearOrder M] [IsStrictOrderedRing M]
  [CanonicallyOrderedAdd M] [SuccAddOrder M]

theorem galaxyShift_surjective (a : NonstandardElem M) :
    Function.Surjective (galaxyShift a) := by
  rintro ⟨x, n, hxa, hax⟩
  rcases le_total a.1 x with hle | hle
  · obtain ⟨c, rfl⟩ := exists_add_of_le hle
    obtain ⟨k, rfl⟩ := mem_range_natCast_of_le_natCast (le_of_add_le_add_left hxa)
    exact ⟨(k : ℤ), Subtype.ext rfl⟩
  · obtain ⟨c, hc⟩ := exists_add_of_le hle
    obtain ⟨k, rfl⟩ := mem_range_natCast_of_le_natCast (le_of_add_le_add_left (hc ▸ hax))
    refine ⟨-(k : ℤ), Subtype.ext ?_⟩
    rw [coe_galaxyShift_neg_natCast]
    exact add_right_cancel (b := (k : M)) ((ominusNat_add_natCast a k).trans hc)

end DiscreteOrderedSemiring
end FirstOrder.Arithmetic
end
