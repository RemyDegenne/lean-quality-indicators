@[expose] public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Matrix

section TransitivityRigidity

variable {𝕜 I J : Type*} [RCLike 𝕜] [Fintype I] [DecidableEq I] [Fintype J]

theorem IsETF.card_eq_or_isSimplexETF_of_three_pretransitive {Φ : Matrix I J 𝕜} {A b a : ℝ}
    (hΦ : IsETF Φ A b a) (hI : 1 < Fintype.card I)
    [h3 : MulAction.IsMultiplyPretransitive (lineSymmetryGroup Φ) J 3] :
    Fintype.card J = Fintype.card I ∨ IsSimplexETF Φ A b a := by
  classical
  have hIn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hJ : 1 < Fintype.card J := lt_of_lt_of_le hI hΦ.card_le_card
  by_cases ha : a = 0
  · exact Or.inl ((hΦ.card_eq_card_iff_coherence_eq_zero hJ).mpr ha)
  · right; have ha_pos : 0 < a := lt_of_le_of_ne hΦ.2.coherence_nonneg (Ne.symm ha)
    have hcard_gt : Fintype.card I < Fintype.card J := lt_of_le_of_ne hΦ.card_le_card fun hEq ↦
      ha ((hΦ.card_eq_card_iff_coherence_eq_zero hJ).mp hEq.symm)
    obtain ⟨j₀, k₀, hjk₀⟩ := Fintype.one_lt_card_iff.mp hJ
    obtain ⟨l₀, -, hl₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({j₀, k₀} : Finset J).card < (Finset.univ : Finset J).card by
        rw [Finset.card_pair hjk₀, Finset.card_univ]; omega)
    have hkl₀ : k₀ ≠ l₀ := fun h ↦ hl₀ (by simp [h])
    have hlj₀ : l₀ ≠ j₀ := fun h ↦ hl₀ (by simp [h])
    let t : 𝕜 := tripleProduct Φ j₀ k₀ l₀
    have htp_const : ∀ j k l : J, j ≠ k → k ≠ l → l ≠ j → tripleProduct Φ j k l = t := by
      intro j k l hjk hkl hlj
      have h3' := (MulAction.isMultiplyPretransitive_iff (G := lineSymmetryGroup Φ) (α := J)
        (n := 3)).mp h3
      have hinj (u v w : J) (huv : u ≠ v) (hvw : v ≠ w) (hwu : w ≠ u) :
          Function.Injective ![u, v, w] := fun p q hpq ↦ by
        fin_cases p <;> fin_cases q <;>
          (first | rfl | exact (huv hpq).elim | exact (huv hpq.symm).elim |
            exact (hvw hpq).elim | exact (hvw hpq.symm).elim |
            exact (hwu hpq).elim | exact (hwu hpq.symm).elim)
      obtain ⟨⟨σ, hσ⟩, hσxy⟩ := h3' ⟨![j, k, l], hinj j k l hjk hkl hlj⟩
        ⟨![j₀, k₀, l₀], hinj j₀ k₀ l₀ hjk₀ hkl₀ hlj₀⟩
      have h0 : σ j = j₀ := congrArg (fun f : Fin 3 ↪ J ↦ f 0) hσxy
      have h1 : σ k = k₀ := congrArg (fun f : Fin 3 ↪ J ↦ f 1) hσxy
      have h2 : σ l = l₀ := congrArg (fun f : Fin 3 ↪ J ↦ f 2) hσxy
      rw [(hΦ.mem_lineSymmetryGroup_iff.mp hσ) j k l hjk hkl hlj, h0, h1, h2]
    have ht_real : star t = t := by
      rw [star_tripleProduct]; exact htp_const j₀ l₀ k₀ hlj₀.symm hkl₀.symm hjk₀.symm
    have hnorm_t : ‖t‖ = a ^ 3 := by
      simp only [t, tripleProduct, norm_mul, hΦ.2.norm_inner_frameCol_of_ne hjk₀,
        hΦ.2.norm_inner_frameCol_of_ne hkl₀, hΦ.2.norm_inner_frameCol_of_ne hlj₀]; ring
    exact isSimplexETF_of_const_real_tripleProduct hΦ hI ha_pos ht_real hnorm_t htp_const

end TransitivityRigidity
end Matrix
end
