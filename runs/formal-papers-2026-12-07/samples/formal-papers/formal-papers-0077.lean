@[expose] public section

noncomputable section

open Module (finrank)

open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Matrix

namespace Papers.arxiv_2412_15709

section FiniteDimensionalComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance instCompleteBasicOne : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

theorem IsOneUniform.inner_eq_div {N : ℕ} (hN : 0 < N) {F G : Fin N → H}
    (h : IsOneUniform F G) (i : Fin N) :
    ⟪G i, F i⟫_ℂ = (((finrank ℂ H : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
  obtain ⟨c, hc⟩ := h.2
  have htr := trace_dualPair_inner_symm_eq_finrank h.isDualPair
  simp_rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htr
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc_eq : c = (finrank ℂ H : ℂ) / (N : ℂ) :=
    eq_div_of_mul_eq hN_ne (by simpa [mul_comm] using htr)
  rw [hc i, hc_eq]
  push_cast
  rfl

end FiniteDimensionalComplete
end Papers.arxiv_2412_15709
end
end
