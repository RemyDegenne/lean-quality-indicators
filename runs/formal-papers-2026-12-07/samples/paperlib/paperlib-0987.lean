@[expose] public section

open Finset MvPolynomial

namespace Automorphic.ContragredientDual

theorem IsUpperUnipotent.cartanWeylInvolution_superdiag_entry {m : ℕ} {R : Type*} [CommRing R]
    {u : (Matrix (Fin (m + 1)) (Fin (m + 1)) R)ˣ}
    (hu : IsUpperUnipotent (u : Matrix (Fin (m + 1)) (Fin (m + 1)) R)) (k : Fin m) :
    (Automorphic.ContragredientDual.cartanWeylInvolution (m + 1) R u :
        Matrix (Fin (m + 1)) (Fin (m + 1)) R) k.castSucc k.succ =
      -(u : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (Fin.rev k).castSucc (Fin.rev k).succ := by
  have hrev_succ : Fin.rev k.succ = (Fin.rev k).castSucc := by
    ext
    have hk := k.isLt
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
    omega
  have hrev_cs : Fin.rev k.castSucc = (Fin.rev k).succ := by
    ext
    have hk := k.isLt
    simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [cartanWeylInvolution_entry, hrev_succ, hrev_cs, hu.inv_superdiag_entry]

end Automorphic.ContragredientDual
end
