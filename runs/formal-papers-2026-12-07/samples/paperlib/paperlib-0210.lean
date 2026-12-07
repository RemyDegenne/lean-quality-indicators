public section

namespace DirichletCharacter

open scoped ArithmeticFunction.Moebius

section Multiplicativity

@[simp, grind =]
theorem primitiveChineseRemainderEquiv_symm_apply_snd_coe {R : Type*} [CommMonoidWithZero R]
    {m n : ℕ} (h : m.Coprime n)
    (χ : {χ : DirichletCharacter R (m * n) // χ.IsPrimitive}) :
    (((primitiveChineseRemainderEquiv h).symm χ).2 : DirichletCharacter R n) =
      ((chineseRemainderMulEquiv h).symm χ.1).2 := by rfl

end Multiplicativity
end DirichletCharacter
end
