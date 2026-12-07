universe u v

namespace Logic.ArithmeticCodingDenumerable

public section

@[simp] theorem envCons_succ {M : Type u} (x : M) (ρ : ℕ → M) (n : ℕ) :
    envCons x ρ (n + 1) = ρ n := by rfl

end
end Logic.ArithmeticCodingDenumerable
