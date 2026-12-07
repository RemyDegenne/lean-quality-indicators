@[expose] public section

namespace Papers.arxiv_2503_06616

open Finset Polynomial

open scoped PowerSeries Topology

section CarlitzStirlingFirst

variable {A : Type*} [CommRing A]

@[simp, grind =] theorem carlitzStirlingFirst_zero_left (n k : ℕ) :
    carlitzStirlingFirst (0 : A) n k = (Nat.signedStirlingFirst n k : A) := by
  rw [carlitzStirlingFirst_def]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp [Nat.stirlingSecond_self]
    · intro m _ hmk
      rcases lt_or_gt_of_ne hmk with hlt | hgt
      · simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
      · simp [zero_pow (by omega : m - k ≠ 0)]
    · intro hk; exact False.elim (hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    rw [Nat.signedStirlingFirst_eq_zero_of_lt hnk, Int.cast_zero]
    exact Finset.sum_eq_zero fun m hm ↦ by
      simp [Nat.stirlingSecond_eq_zero_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hm) hnk)]

end CarlitzStirlingFirst
end Papers.arxiv_2503_06616
end
