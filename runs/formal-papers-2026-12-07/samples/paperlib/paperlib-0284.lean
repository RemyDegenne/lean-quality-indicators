@[expose] public section

open scoped TensorProduct

noncomputable section

namespace LieAlgebra

section CoframeAndDiff

variable {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]

variable {J : HermitianStructure L} {n : ℕ}

namespace HermitianStructure.UnitaryFrame

theorem ceDeriv_form (e : J.UnitaryFrame n) (i : Fin n) :
    e.ceDeriv (e.form i) =
      -(1 / 2 : ℂ) • ∑ j : Fin n, ∑ k : Fin n, e.structC i j k • (e.form j * e.form k) -
        ∑ j : Fin n, ∑ k : Fin n, star (e.structD j i k) • (e.form j * e.formBar k) := by
  rw [← e.del_add_dbar, e.del_form, e.dbar_form, sub_eq_add_neg]

end HermitianStructure.UnitaryFrame
end CoframeAndDiff
end LieAlgebra
end
end
