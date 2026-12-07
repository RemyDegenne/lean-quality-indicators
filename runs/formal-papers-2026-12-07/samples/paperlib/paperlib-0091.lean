public section

open AlgebraicGeometry CategoryTheory

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

section Weights

variable {d : ℕ}

theorem weightVal_mul (v : Fin d → ℚ) {R : Type*} [CommSemiring R] [IsDomain R]
    {φ ψ : MvPolynomial (Fin d) R} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) :
    weightVal v (φ * ψ) (mul_ne_zero hφ hψ) = weightVal v φ hφ + weightVal v ψ hψ := by
  classical
  apply le_antisymm
  · let S₁ := φ.support.filter fun m ↦ monomialWeight v m = weightVal v φ hφ
    let S₂ := ψ.support.filter fun m ↦ monomialWeight v m = weightVal v ψ hψ
    have hS₁ : S₁.Nonempty :=
      let ⟨m, hm, hwm⟩ := exists_mem_support_weightVal_eq v hφ; ⟨m, Finset.mem_filter.mpr ⟨hm, hwm⟩⟩
    have hS₂ : S₂.Nonempty :=
      let ⟨m, hm, hwm⟩ := exists_mem_support_weightVal_eq v hψ; ⟨m, Finset.mem_filter.mpr ⟨hm, hwm⟩⟩
    let toLexFun : (Fin d →₀ ℕ) → Lex (Fin d → ℕ) := fun m ↦ toLex (m : Fin d → ℕ)
    obtain ⟨m₁, hm₁S, hm₁min⟩ := Finset.exists_min_image S₁ toLexFun hS₁
    obtain ⟨m₂, hm₂S, hm₂min⟩ := Finset.exists_min_image S₂ toLexFun hS₂
    obtain ⟨hm₁, hwm₁⟩ := Finset.mem_filter.mp hm₁S
    obtain ⟨hm₂, hwm₂⟩ := Finset.mem_filter.mp hm₂S
    have hmem_prod : m₁ + m₂ ∈ (φ * ψ).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul, Finset.sum_eq_single (m₁, m₂)]
      · exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm₁)
          (MvPolynomial.mem_support_iff.mp hm₂)
      · rintro ⟨a, b⟩ hab hne
        by_cases ha : φ.coeff a = 0
        · simp [ha]
        by_cases hb : ψ.coeff b = 0
        · simp [hb]
        exfalso
        have hasupp : a ∈ φ.support := MvPolynomial.mem_support_iff.mpr ha
        have hbsupp : b ∈ ψ.support := MvPolynomial.mem_support_iff.mpr hb
        have hsum : a + b = m₁ + m₂ := Finset.mem_antidiagonal.mp hab
        have hwa := weightVal_le_of_mem_support v hφ hasupp
        have hwb := weightVal_le_of_mem_support v hψ hbsupp
        have hwsum : monomialWeight v a + monomialWeight v b =
            weightVal v φ hφ + weightVal v ψ hψ := by
          rw [← monomialWeight_add, hsum, monomialWeight_add, hwm₁, hwm₂]
        have hlea : toLexFun m₁ ≤ toLexFun a :=
          hm₁min a (Finset.mem_filter.mpr ⟨hasupp, by linarith⟩)
        have hleb : toLexFun m₂ ≤ toLexFun b :=
          hm₂min b (Finset.mem_filter.mpr ⟨hbsupp, by linarith⟩)
        have hadd_lex : toLexFun a + toLexFun b = toLexFun m₁ + toLexFun m₂ := by
          change toLex ((a : Fin d → ℕ) + (b : Fin d → ℕ)) =
            toLex ((m₁ : Fin d → ℕ) + (m₂ : Fin d → ℕ))
          exact congrArg toLex (funext fun i ↦ by
            simpa [Finsupp.add_apply] using congrFun (congrArg DFunLike.coe hsum) i)
        have ha_eq : a = m₁ := by
          by_contra hane
          have hlta : toLexFun m₁ < toLexFun a :=
            lt_of_le_of_ne hlea fun heq ↦
              hane (Finsupp.ext fun i ↦ congrFun (toLex.injective heq.symm) i)
          exact (add_lt_add_of_lt_of_le hlta hleb).ne hadd_lex.symm
        exact hne (Prod.ext ha_eq (add_left_cancel (ha_eq ▸ hsum)))
      · intro hnot; exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    exact (weightVal_le_of_mem_support v (mul_ne_zero hφ hψ) hmem_prod).trans_eq
      (by rw [monomialWeight_add, hwm₁, hwm₂])
  · rw [le_weightVal_iff]; intro m hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul φ ψ hm)
    rw [monomialWeight_add]
    exact add_le_add (weightVal_le_of_mem_support v hφ hm₁) (weightVal_le_of_mem_support v hψ hm₂)

end Weights
end PaperLib.MvPolynomial
end
