namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

section EmptyTetrahedronInjective

variable (F : Type*) [Field F] [Fintype F]

theorem injective_toricPolyEval_emptyTetrahedron (hq : 3 ≤ Fintype.card F)
    {s t : ℤ} (ht : 1 ≤ t) (hcop : IsCoprime s t) :
    Function.Injective (toricPolyEval F (S := emptyTetrahedronVertices s t)) := by
  classical
  have ht0 : t ≠ 0 := by omega
  let q := Fintype.card F
  let g := Nat.gcd t.natAbs (q - 1)
  have hqZ : (3 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  have hg_le : g ≤ q - 1 := Nat.gcd_le_right _ (by omega)
  have hM2_lt : (q - 1) ^ 2 < (q - 1) ^ 3 := by
    dsimp only [q]
    zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega]
    have hpos : (0 : ℤ) < ((Fintype.card F : ℤ) - 2) * ((Fintype.card F : ℤ) - 1) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_pos (by linarith))
    linarith
  have hM1_lt : q * g + (q - 1) * (q - 3) < (q - 1) ^ 3 := by
    have h1 : q * g + (q - 1) * (q - 3) ≤ q * (q - 1) + (q - 1) * (q - 3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left q hg_le) _
    have h2 : q * (q - 1) + (q - 1) * (q - 3) < (q - 1) ^ 3 := by
      dsimp only [q]
      zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega]
      have hpos : (0 : ℤ) < ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 2) ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_pos (by linarith))
      linarith
    exact lt_of_le_of_lt h1 h2
  refine injective_toricPolyEval_of_zeroCount_lt F (emptyTetrahedronVertices s t) fun coeff hc ↦ ?_
  obtain ⟨a, b, c, d, rfl, hne_iff⟩ := eq_emptyTetrahedronCoeff F ht0 coeff
  have hne := hne_iff.mp hc
  by_cases hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
  · exact lt_of_le_of_lt
      (toricZeroCount_emptyTetrahedron_of_exists_zero F ht0 hcop hne hzero) hM2_lt
  · push Not at hzero
    exact lt_of_le_of_lt
      (toricZeroCount_emptyTetrahedron_of_ne_zero F hq ht0 hcop
        hzero.1 hzero.2.1 hzero.2.2.1 hzero.2.2.2) hM1_lt

end EmptyTetrahedronInjective
end
end Papers.arxiv_2103_16763
