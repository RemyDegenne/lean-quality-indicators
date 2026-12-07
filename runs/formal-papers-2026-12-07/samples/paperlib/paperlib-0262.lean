public section

open Filter Metric Polynomial Set

open scoped Polynomial Topology

namespace Polynomial

theorem not_beraha_kahane_weiss_recurrence_without_minimality :
    let f : Fin 2 → ℂ[X] := ![Polynomial.X + 1, -Polynomial.X]
    let init : Fin 2 → ℂ[X] := ![1, Polynomial.X]
    (∀ n, linearRecurrenceSeq f init n = Polynomial.X ^ n) ∧
    (∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable) ∧
    (∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (linearRecurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (linearRecurrenceCharPoly f z).IsRoot μ →
          ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ)) ∧
    (∃ lam : Fin 2 → ℂ,
      linearRecurrenceCharPoly f (1 / 2) = ∏ j : Fin 2, (X - C (lam j)) ∧
        (∃ j : Fin 2, (∀ i : Fin 2, i ≠ j → ‖lam i‖ < ‖lam j‖) ∧
          linearRecurrenceDominantCoeff f init (1 / 2) (lam j) = 0)) ∧
    ¬ IsLimitOfZeros (linearRecurrenceSeq f init) (1 / 2) := by
  dsimp only
  refine ⟨linearRecurrenceSeq_X_pow_two, charPoly_one_add_neg_X_hyps.1,
    charPoly_one_add_neg_X_hyps.2, ?_, ?_⟩
  · let lam : Fin 2 → ℂ := ![1, 1 / 2]
    have hsplit : linearRecurrenceCharPoly (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
        (1 / 2) = ∏ j : Fin 2, (X - C (lam j)) := by
      rw [linearRecurrenceCharPoly_one_add_neg_X, Fin.prod_univ_two]
      simp [lam]
    have hinj : Function.Injective lam := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
    let α : Fin 2 → ℂ := ![0, 1]
    have hinit : ∀ i : Fin 2,
        ∑ j : Fin 2, α j * (lam j) ^ (i : ℕ) = (![(1 : ℂ[X]), Polynomial.X] i).eval (1 / 2) :=
      fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two, α, lam]
    have hα0 : linearRecurrenceDominantCoeff
        (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
        (![1, Polynomial.X] : Fin 2 → ℂ[X]) (1 / 2) (lam 0) = 0 :=
      (linearRecurrenceDominantCoeff_eq_binetCoeff (by omega) _ _ (1 / 2) α lam hsplit hinj
        hinit 0).trans (by simp [α])
    refine ⟨lam, hsplit, ⟨0, fun i hi ↦ ?_, hα0⟩⟩
    fin_cases i
    · exact absurd rfl hi
    · simp only [lam, Matrix.cons_val_zero, norm_one]
      norm_num
  · rw [show linearRecurrenceSeq (![Polynomial.X + 1, -Polynomial.X] : Fin 2 → ℂ[X])
        (![1, Polynomial.X] : Fin 2 → ℂ[X]) = fun n ↦ (Polynomial.X : ℂ[X]) ^ n from
        _root_.funext linearRecurrenceSeq_X_pow_two]
    refine not_isLimitOfZeros_of_roots_eq_zero (by norm_num) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn z hz ↦ ?_⟩
    rw [IsRoot.def, eval_pow, eval_X] at hz
    by_contra h0
    exact pow_ne_zero n h0 hz

end Polynomial
end
