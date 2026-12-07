@[expose] public section

namespace Matrix.SymplecticGroup

open PaperLib.Matrix.SymplecticGroup

theorem dvd_minkowskiNumber_two_mul_of_forall_dvd_natCard_zmod {g D : ℕ}
    (h : ∀ (q : ℕ) [Fact q.Prime], 3 ≤ q →
      D ∣ Nat.card (Matrix.symplecticGroup (Fin g) (ZMod q))) :
    D ∣ PaperLib.Nat.minkowskiNumber (2 * g) := by
  rw [← setGcd_oddPrimeSymplecticCardSet g]
  refine PaperLib.Nat.dvd_setGcd fun d hd ↦ ?_
  rcases (mem_oddPrimeSymplecticCardSet_iff g d).mp hd with ⟨q, hq, hq3, rfl⟩
  exact h q hq3

end Matrix.SymplecticGroup
end
