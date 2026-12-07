public section

universe u v w w₁ w₂

namespace TenseFormula

variable {P : Type u} {Q : Type v} {R' : Type*} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

@[simp, grind =] theorem subst_var (σ : P → TenseFormula Q) (p : P) :
    (var p).subst σ = σ p := by rfl

end TenseFormula
end
