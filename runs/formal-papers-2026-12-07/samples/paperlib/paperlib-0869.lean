public section

open Complex CongruenceSubgroup Filter Function MeasureTheory Set

open Matrix hiding one_zpow zpow_neg

open Matrix.SpecialLinearGroup

open UpperHalfPlane hiding I

open scoped BigOperators MatrixGroups ModularForm Real Topology

namespace PaperLib.ModularForm

open PaperLib.ModularForm

theorem peterssonCharKloostermanSum_succ {N : ℕ} (χ : MulChar (ZMod N) ℂ)
    (m n : ℤ) (c : ℕ) :
    peterssonCharKloostermanSum χ m n (c + 1) =
      if h : N ∣ c + 1 then ∑ x : (ZMod (c + 1))ˣ,
        χ⁻¹ (Units.map (ZMod.castHom h (ZMod N)).toMonoidHom x) *
          ZMod.stdExpChar (c + 1)
            ((m : ZMod (c + 1)) * ↑x⁻¹ + (n : ZMod (c + 1)) * (x : ZMod (c + 1)))
      else 0 := rfl

end PaperLib.ModularForm
end
