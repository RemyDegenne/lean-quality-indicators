@[expose] public section

namespace TauCeti

open Finset MvPolynomial

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem esymmFinset_of_nonneg (S : Finset (Fin n)) {m : ℤ} (hm : 0 ≤ m) :
    esymmFinset (R := R) S m =
      ∑ T ∈ Finset.powersetCard m.toNat S, ∏ j ∈ T, laurentVar (R := R) j 1 := by
  rw [esymmFinset_def, ite_eq_left hm]

end TauCeti
end
