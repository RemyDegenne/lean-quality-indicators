public section

open Matrix OnePoint

open scoped MatrixGroups BigOperators

namespace PaperLib.NumberTheory.Automorphic.ModularSymbolManin

section SL2GeneratorsAndManin

@[simp] theorem neg_sl2_smul (g : SL(2, ℤ)) (x : ModularSymbol) : (-g) • x = g • x := by
  have h : Matrix.SpecialLinearGroup.mapGL ℚ (-g) = -(Matrix.SpecialLinearGroup.mapGL ℚ g) := by
    ext i j; simp
  change gl2End (Matrix.SpecialLinearGroup.mapGL ℚ (-g)) x =
    gl2End (Matrix.SpecialLinearGroup.mapGL ℚ g) x
  rw [h, gl2End_neg]

end SL2GeneratorsAndManin
end PaperLib.NumberTheory.Automorphic.ModularSymbolManin
end
