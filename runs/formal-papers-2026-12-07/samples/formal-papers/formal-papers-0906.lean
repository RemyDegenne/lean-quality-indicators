public section

noncomputable section

namespace Papers.arxiv_2204_10309

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability

open scoped ENNReal Finset NNReal

section Witnesses

theorem hasMultisetCoverOfCostLe_multinomial_excursion_pair_basis_fin_two :
    let N : ℕ := 1
    let L : ℝ := 8 * (10 : ℝ) ^ 27
    let μ : StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
        nonneg := fun _ ↦ bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let Λ : Set (Fin 2 → ℝ) := {![1, 0], ![0, 1]}
    (8 * (10 : ℝ) ^ 27 ≤ L ∧ 1 ≤ N ∧ Λ.Nonempty ∧
      (∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x) ∧
      (∀ S : Fin 2 → ℕ,
        BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ)) ∧
      0 < (∫ W : Fin 2 → ℕ,
        sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
        ∂multinomialMeasure N μ)) ∧
    HasMultisetCoverOfCostLe (fun x : Fin 2 ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2)
      {S : Fin 2 → ℕ |
        L * (∫ W : Fin 2 → ℕ,
          sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
          ∂multinomialMeasure N μ) ≤
          sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ)} := by
  intro N L μ Λ
  have hΛ : Λ.Nonempty := ⟨![1, 0], Or.inl rfl⟩
  have hfin : Λ.Finite := (Set.finite_singleton _).insert _
  have hnn : ∀ lam ∈ Λ, ∀ x : Fin 2, 0 ≤ lam x := by
    rintro lam (rfl | rfl) x <;> fin_cases x <;> norm_num
  have hbdd : ∀ S : Fin 2 → ℕ,
      BddAbove ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (S x : ℝ) * lam x) '' Λ) :=
    fun S ↦ (hfin.image _).bddAbove
  have hμ0 : 0 < (μ.weights 0 : ℝ) := by
    simp [μ]
  have hE : 0 < (∫ W : Fin 2 → ℕ,
      sSup ((fun lam : Fin 2 → ℝ ↦ ∑ x : Fin 2, (W x : ℝ) * lam x) '' Λ)
      ∂multinomialMeasure N μ) :=
    (integral_multinomial_sSup_pos_iff le_rfl μ hΛ hnn hbdd).mpr
      ⟨![1, 0], Or.inl rfl, 0, hμ0, by norm_num⟩
  exact ⟨⟨le_rfl, le_rfl, hΛ, hnn, hbdd, hE⟩,
    hasMultisetCoverOfCostLe_multinomial_excursion le_rfl le_rfl μ hΛ hnn hbdd hE⟩

end Witnesses
end Papers.arxiv_2204_10309
end
end
