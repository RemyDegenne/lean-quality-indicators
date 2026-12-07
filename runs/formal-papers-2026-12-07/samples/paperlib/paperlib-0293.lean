public section

namespace MvPolynomial

theorem exists_eq_C_of_eval_mul_exp_add_eq_eval {σ : Type*} {N₁ N₂ R d₁ d₂ : MvPolynomial σ ℂ}
    {c : ℂ} (hR : R ≠ 0) (hd : d₂ - d₁ = C c)
    (hsum : ∀ z : σ → ℂ,
      eval z N₁ * Complex.exp (eval z d₁) + eval z N₂ * Complex.exp (eval z d₂) = eval z R) :
    ∃ c₁ : ℂ, d₁ = C c₁ ∧ d₂ = C (c₁ + c) := by
  have hd₂ : d₂ = d₁ + C c := eq_add_of_sub_eq' hd
  have hcomb : ∀ z : σ → ℂ,
      eval z (N₁ + C (Complex.exp c) * N₂) * Complex.exp (eval z d₁) = eval z R := fun z ↦ by
    rw [← hsum z, hd₂, map_add, map_mul, eval_C, map_add, eval_C, Complex.exp_add]; ring
  have hQ_ne : N₁ + C (Complex.exp c) * N₂ ≠ 0 := fun h0 ↦
    hR (MvPolynomial.funext fun z ↦ by
      have hz := hcomb z; rw [h0, map_zero, zero_mul] at hz; simpa using hz.symm)
  obtain ⟨c₁, hc₁⟩ := eq_C_of_eval_mul_exp_eq_eval hQ_ne hcomb
  exact ⟨c₁, hc₁, by rw [hd₂, hc₁, ← map_add]⟩

end MvPolynomial
end
