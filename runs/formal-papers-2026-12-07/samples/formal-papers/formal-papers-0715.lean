public section

namespace Papers.arxiv_1912_11750

open TauCeti

section BasicProperties

theorem intHilbertSymbol_self (p : ℕ) [Fact p.Prime] {m : ℤ} (hm : m ≠ 0) :
    intHilbertSymbol p m m = intHilbertSymbol p m (-1) := by
  rw [intHilbertSymbol_eq_tauCeti p hm hm,
    intHilbertSymbol_eq_tauCeti p hm (by norm_num)]
  have hu : Units.mk0 ((-1 : ℤ) : ℚ_[p]) (Int.cast_ne_zero.mpr (by norm_num)) = (-1 : ℚ_[p]ˣ) :=
    Units.ext (by simp)
  rw [hu, hilbertSymbol_self]

end BasicProperties
end Papers.arxiv_1912_11750
end
