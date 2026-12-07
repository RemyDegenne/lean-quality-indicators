@[expose] public section

noncomputable section

open Filter

open scoped Topology

namespace Papers.arxiv_2210_09247

section TrajectoryWindows

variable {n m : ℕ}

theorem flatOutputTraj_flatOutputOfXU
    {f : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ)}
    {g : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin m → ℝ)}
    {ψ : ℤ → (Fin n → ℝ) × (Fin m → ℝ) → (Fin n → ℝ) × (Fin m → ℝ)}
    {x : ℤ → Fin n → ℝ} {u : ℤ → Fin m → ℝ} {q₁ q₂ : ℕ} (k : ℤ)
    (hx : IsDiscreteTrajectory f x u)
    (hψ : ∀ β : ℕ, β < q₁ →
      (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ))) =
        ψ (k - (β + 1 : ℤ)) (x (k - (β : ℤ)), g (k - (β + 1 : ℤ))
          (x (k - (β + 1 : ℤ)), u (k - (β + 1 : ℤ)))))
    (Φ : ℤ → StateInputWindow n m q₁ q₂ → (Fin m → ℝ)) :
    flatOutputTraj g x u (flatOutputOfXU f ψ Φ) k = Φ k (stateInputWindowTraj q₁ q₂ x u k) := by
  rw [flatOutputTraj_def, flatOutputOfXU_def, shiftCoordToStateInputWindow_trajJet hx hψ]

end TrajectoryWindows
end Papers.arxiv_2210_09247
end
end
