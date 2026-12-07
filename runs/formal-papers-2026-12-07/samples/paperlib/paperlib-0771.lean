@[expose] public section

namespace NumberTheory.UnitaryShimura.HasseJetTransversality

open Finset Finsupp Matrix MvPowerSeries

open NumberTheory.UnitaryShimura.VerschiebungRankLocus

section BlockSchurComplement

theorem schurComplement_unipotent_invariance {m k R : Type*}
    [Fintype m] [DecidableEq m] [CommRing R]
    {A : Matrix m m R} (hA : IsUnit A.det)
    (B : Matrix m k R) (C : Matrix k m R) (D : Matrix k k R)
    (Y : Matrix k m R) (Z : Matrix m k R) :
    schurComplement A (A * Z + B) (Y * A + C) (Y * A * Z + Y * B + C * Z + D) =
      schurComplement A B C D := by
  rw [schurComplement_def, schurComplement_def]
  have hexpand :
      (Y * A + C) * A⁻¹ * (A * Z + B) =
        ((Y * A * A⁻¹) * (A * Z) + (Y * A * A⁻¹) * B) +
          (C * (A⁻¹ * (A * Z)) + C * (A⁻¹ * B)) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hYA : Y * A * A⁻¹ = Y := Matrix.mul_nonsing_inv_cancel_right A Y hA
  have hAZ : A⁻¹ * (A * Z) = Z := Matrix.nonsing_inv_mul_cancel_left A Z hA
  rw [hexpand, hYA, hAZ]
  simp only [Matrix.mul_assoc]
  abel

end BlockSchurComplement
end NumberTheory.UnitaryShimura.HasseJetTransversality
end
