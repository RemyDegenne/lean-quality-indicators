public section

namespace PaperLib.ComplexReflectionGroup

open _root_.ComplexReflectionGroup

open scoped commutatorElement

section HessianGroupG26Realization

@[simp] theorem inner_g26Root4 (v : Fin 3 → ℂ) : inner ℂ g26Root4 v = v 0 + v 1 + v 2 := by
  simp [g26Root4, inner_fin_apply, Fin.sum_univ_three]

end HessianGroupG26Realization
end PaperLib.ComplexReflectionGroup
end
