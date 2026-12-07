public section

namespace PaperLib

universe u v w

namespace BiHomLieAlgebra.Examples

theorem swapIdCommutator_bracket_eq_zero : swapIdCommutator.bracket = 0 :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    let A := BiHomAlgebra.Examples.swapIdTwist
    have hlt (u : ℤ × ℤ) : A.leftTwist u = (u.2, u.1) := rfl
    have hrt (u : ℤ × ℤ) : A.rightTwist u = u := rfl
    have hli : A.leftInv (A.rightTwist y) = (y.2, y.1) :=
      BiHomAlgebra.Examples.instIsRegularSwapIdTwist.bijective_leftTwist.injective
        (by rw [A.leftTwist_leftInv, hlt, hrt])
    have h0 : A.rightInv x = x := by rw [← hrt (A.rightInv x), A.rightTwist_rightInv]
    change A.mul x y - A.mul (A.leftInv (A.rightTwist y)) (A.leftTwist (A.rightInv x)) = 0
    rw [hli, h0, hlt]; change (x.2 * y.1, x.1 * y.2) - (y.1 * x.2, y.2 * x.1) = 0
    ext <;> dsimp <;> ring

end BiHomLieAlgebra.Examples
end PaperLib
end
