public section

namespace Papers.arxiv_2506_08256

open FirstOrder FirstOrder.Language Polynomial

namespace PosConeIntPoly

theorem section2_no_even_or_odd_seq (n : ℕ) :
    ∃ start : PosConeIntPoly, ∀ k < n,
      (¬∃ m : PosConeIntPoly, start + aNum k = aNum 2 * m) ∧
      (¬∃ m : PosConeIntPoly, start + aNum k = aNum 2 * m + 1) := by
  let start : PosConeIntPoly :=
    ⟨X + 1, Or.inr (by
      have h1 : (1 : ℤ[X]).degree < (X : ℤ[X]).degree := by simp
      rw [add_comm, leadingCoeff_add_of_degree_lt h1, leadingCoeff_X]
      exact zero_lt_one)⟩
  refine ⟨start, fun k _ ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    have h1 := congrArg (fun f : PosConeIntPoly ↦ f.val.coeff 1) hm
    simp only [add_val, mul_val, aNum_val, start, coeff_add, coeff_X, coeff_one, coeff_C,
      coeff_C_mul, Nat.cast_ofNat, one_ne_zero, ↓reduceIte] at h1
    omega
  · rintro ⟨m, hm⟩
    have h1 := congrArg (fun f : PosConeIntPoly ↦ f.val.coeff 1) hm
    simp only [add_val, mul_val, aNum_val, one_val, start, coeff_add, coeff_X, coeff_one, coeff_C,
      coeff_C_mul, Nat.cast_ofNat, one_ne_zero, ↓reduceIte] at h1
    omega

end PosConeIntPoly
end Papers.arxiv_2506_08256
end
