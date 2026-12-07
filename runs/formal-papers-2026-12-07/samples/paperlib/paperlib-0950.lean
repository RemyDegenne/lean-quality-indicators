public noncomputable section

open Matrix PaperLib.Algebra.KTheory

open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex

open scoped commutatorElement

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergUnstableLift

universe u

@[simp]
theorem pureToStable_weylSteinberg (N : ℕ) (R : Type u) [CommRing R] {i j : Fin N} (hij : i ≠ j)
    (u : Rˣ) :
    pureToStable N R (weylSteinberg N R hij u) =
      Algebra.KTheory.steinbergWeyl (Fin.val_injective.ne hij) u := by
  have hdef : weylSteinberg N R hij u =
      steinbergGenOf N R hij (u : R) *
        steinbergGenOf N R hij.symm (-((u⁻¹ : Rˣ) : R)) *
        steinbergGenOf N R hij (u : R) :=
    rfl
  rw [hdef, map_mul, map_mul, pureToStable_gen, pureToStable_gen, Algebra.KTheory.steinbergWeyl_def]

end PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergUnstableLift
end
