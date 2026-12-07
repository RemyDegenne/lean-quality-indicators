public section

open scoped HahnSeries

namespace Papers.arxiv_2301_09958

section LaurentRing

variable {A : Type*}

lemma mkLaurentSeries_def [Finite A] (c : (A →₀ ℤ) → ZMod 2)
    (hc : ∃ N : ℤ, ∀ n, c n ≠ 0 → ∀ a, N ≤ n a) :
    mkLaurentSeries c hc = ⟨c, (isPWO_support_iff_bddBelow c).mpr hc⟩ := by rfl

end LaurentRing
end Papers.arxiv_2301_09958
end
