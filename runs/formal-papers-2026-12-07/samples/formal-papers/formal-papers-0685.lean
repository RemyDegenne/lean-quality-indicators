public section

noncomputable section

namespace Papers.arxiv_2410_20570

open InnerProductSpace Laplacian Matrix MeasureTheory

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

theorem waveMatrix9Dissipative_def (lam mu zeta gamma chi alpha rho ς k : ℝ) (n : Vec3) :
    waveMatrix9Dissipative lam mu zeta gamma chi alpha rho ς k n =
      quasicrystalBlockMatrix rho ς
        (waveK1 lam mu rho k n)
        (waveK2 chi alpha k n)
        (waveK3Dissipative zeta gamma ς k n) := by rfl

end Papers.arxiv_2410_20570
end
end
