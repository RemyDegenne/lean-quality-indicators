public section

namespace Papers.arxiv_2403_11806

open Matrix

open scoped ComplexConjugate InnerProductSpace Topology

theorem trueHessian_ne_claimedHessian {srv : MECServer} {u : UserTask}
    (hsrv : srv.IsPositive) (hu : u.IsPositive) (β : ℝ) {fM : ℝ} (hf : fM ≠ 0) :
    trueHessian srv u β fM 0 1 < 0 ∧
      trueHessian srv u β fM 0 1 ≠ claimedHessian srv u β fM 0 1 := by
  have hK : 0 < mecWorkload srv u := mecWorkload_pos hsrv hu
  have hlt : -(mecWorkload srv u) / fM ^ 2 < 0 := by
    rw [neg_div]
    exact neg_neg_of_pos (div_pos hK (sq_pos_of_ne_zero hf))
  have hval : trueHessian srv u β fM 0 1 = -(mecWorkload srv u) / fM ^ 2 := by
    simp [trueHessian, mecWorkload]
  have hclaim : claimedHessian srv u β fM 0 1 = 0 := by
    simp [claimedHessian]
  rw [hval, hclaim]
  exact ⟨hlt, hlt.ne⟩

end Papers.arxiv_2403_11806
end
