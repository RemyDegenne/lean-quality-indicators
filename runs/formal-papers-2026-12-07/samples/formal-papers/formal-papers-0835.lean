namespace Papers.arxiv_1205_4203

public section

open scoped Topology NNReal Matrix

theorem orbitronLyapunov_rotZPhase
    (M α h lam0 ω lam1 lam2 r0 p0 n0 μ : ℝ) (g : Circle) (z : PhaseSpace) :
    orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ (rotZPhase g z) =
      orbitronLyapunov M α h lam0 ω lam1 lam2 r0 p0 n0 μ z := by
  simp only [orbitronLyapunov_def, orbitronLyapunov12_def, effHamiltonian_rotZPhase,
    angularMomZ_rotZPhase, casimirOne_rotZPhase, casimirTwo_rotZPhase]

end
end Papers.arxiv_1205_4203
