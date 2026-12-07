@[expose] public section

namespace Papers.arxiv_2208_06637

open SimpleGraph

open scoped InnerProductSpace Matrix

section WholeGraphEigenpairs

variable {V : Type*} [Fintype V]

theorem wholeEigenvalue_one_pos {G : SimpleGraph V} {ω : V → V → ℝ} {μ : V → ℝ}
    (h1 : 1 < Fintype.card V) (hG : IsWeightedGraph G ω μ) :
    0 < wholeEigenvalue ω μ ⟨1, h1⟩ := by
  have hnn := wholeEigenvalue_nonneg hG ⟨1, h1⟩
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · have hposV : 0 < Fintype.card V := lt_trans Nat.zero_lt_one h1
    obtain ⟨c₀, hc₀, hψ₀⟩ := wholeEigenvec_zero_const hG hposV
    obtain ⟨c₁, hc₁, hψ₁⟩ := wholeEigenvec_const_of_eigenvalue_zero hG hzero.symm
    have horth := wholeEigenvec_orthonormal hG ⟨0, hposV⟩ ⟨1, h1⟩
    have hne : (⟨0, hposV⟩ : Fin (Fintype.card V)) ≠ ⟨1, h1⟩ := by simp [Fin.ext_iff]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at horth
    have hvol : 0 < ∑ x : V, μ x := by
      obtain ⟨x₀⟩ := hG.connected.nonempty
      exact Finset.sum_pos' (fun x _ ↦ (hG.mu_pos x).le) ⟨x₀, Finset.mem_univ x₀, hG.mu_pos x₀⟩
    have hprod : graphIntegral μ Finset.univ
          (fun x ↦ wholeEigenvec ω μ ⟨0, hposV⟩ x * wholeEigenvec ω μ ⟨1, h1⟩ x) =
        (c₀ * c₁) * ∑ x : V, μ x := by
      rw [graphIntegral_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hψ₀ x, hψ₁ x]; ring
    rw [hprod] at horth
    rcases mul_eq_zero.mp horth with hcc | hsum
    · exact absurd hcc (mul_ne_zero hc₀ hc₁)
    · linarith

end WholeGraphEigenpairs
end Papers.arxiv_2208_06637
end
