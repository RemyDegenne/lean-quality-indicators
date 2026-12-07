public section

namespace Papers.arxiv_2107_08081

open Matrix Module Polynomial Set

open scoped InnerProductSpace RealInnerProductSpace

section SimultaneousDiagonalization

variable {A V : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem dual_eq_or_eq_neg_of_sq_eq (lam mu : Module.Dual ℝ A)
    (hsq : ∀ a : A, (mu a) ^ 2 = (lam a) ^ 2) :
    mu = lam ∨ mu = -lam := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hne1, hne2⟩ := hnot
  have hex1 : ∃ u : A, mu u ≠ lam u := by
    by_contra hall; push Not at hall; exact hne1 (LinearMap.ext hall)
  have hex2 : ∃ v : A, mu v ≠ -lam v := by
    by_contra hall; push Not at hall
    exact hne2 (LinearMap.ext fun x ↦ hall x)
  obtain ⟨u, hu⟩ := hex1
  obtain ⟨v, hv⟩ := hex2
  have hu_eq : mu u = -lam u := (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq u)).resolve_left hu
  have hv_eq : mu v = lam v := (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq v)).resolve_right hv
  have huv := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq (u + v))
  simp only [map_add, hu_eq, hv_eq] at huv
  rcases huv with h1 | h2
  · have hlam_u : lam u = 0 := by linarith
    exact hu (by rw [hu_eq, hlam_u, neg_zero])
  · have hlam_v : lam v = 0 := by linarith
    exact hv (by rw [hv_eq, hlam_v, neg_zero])

end SimultaneousDiagonalization
end Papers.arxiv_2107_08081
end
