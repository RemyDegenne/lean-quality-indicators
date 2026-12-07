public section

open Filter MeasureTheory Metric Module Set Topology

open scoped InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_1503_04531

noncomputable section

section ReachabilityAndClosure

variable {N : ℕ}

theorem not_literal_th_closure [NeZero N] (V : SymMatrix N) {h : ℝ} (hh : 0 < h) (m : ℕ) :
    closure (reachableSet (V : Matrix (Fin N) (Fin N) ℝ) m 0) ≠
      energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
  intro heq
  have h0_mem : (0 : PhaseSpace N) ∈ energySurface (V : Matrix (Fin N) (Fin N) ℝ) h := by
    rw [← heq, closure_reachableSet_zero_eq_singleton]; exact Set.mem_singleton 0
  rw [mem_energySurface_iff, hamiltonian_def] at h0_mem
  simp only [pPart_zero, qPart_zero, map_zero, inner_zero_left, mul_zero, add_zero] at h0_mem
  linarith

end ReachabilityAndClosure
end
end Papers.arxiv_1503_04531
end
