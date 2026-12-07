@[expose] public section

open Finset Function Optimization Relation

namespace Papers.arxiv_2110_09569

section Soundness

theorem SatisfiesNasBenchMilp.arcCount_activeDigraph_le {V M S : ℕ}
    {m : Fin V → Fin V → ℝ} {w : Fin V → Fin S → ℝ} {z : Fin V → ℝ}
    (h : SatisfiesNasBenchMilp V M S m w z) :
    (activeDigraph m z).arcCount ≤ M := by
  have hcast : ((activeDigraph m z).arcCount : ℝ) ≤ (M : ℝ) := by
    rw [cast_arcCount_activeDigraph_eq_sum (fun _ _ hij ↦ h.m_binary hij)
      (fun _ _ hij hm1 ↦ h.z_eq_zero_of_m_eq_one hij hm1)]
    exact h.arcCount_sum_le
  exact Nat.cast_le.mp hcast

end Soundness
end Papers.arxiv_2110_09569
end
