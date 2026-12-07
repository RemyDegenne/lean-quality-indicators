@[expose] public section

namespace NumberTheory.UnitaryShimura.VerschiebungRankLocus

open Finset Matrix

section ArtinianModPrimePowLifting

theorem isUnit_zmodPrimePowToPrimeHom_iff (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 1 ≤ k)
    (u : ZMod (p ^ k)) :
    IsUnit (zmodPrimePowToPrimeHom p hk u) ↔ IsUnit u :=
  isUnit_iff_of_surjective_of_isNilpotent_ker (surjective_zmodPrimePowToPrimeHom p hk)
    (fun _ hx ↦ isNilpotent_of_zmodPrimePowToPrimeHom_eq_zero p hk hx) u

end ArtinianModPrimePowLifting
end NumberTheory.UnitaryShimura.VerschiebungRankLocus
end
