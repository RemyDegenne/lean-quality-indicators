public section

noncomputable section

open CategoryTheory Convexity ExteriorCalculus MeasureTheory TauCeti

open scoped ContDiff EuclideanSpace Manifold Simplicial

namespace PaperLib.Geometry.DeRhamSimplexHodgeInterop

universe u v

section CubeParameterization

theorem cubeToFullSimplex_apply_coord {n : ℕ} (t : Fin n → unitInterval) (i : Fin n) :
    (cubeToFullSimplex n t).1 i = (Convexity.StdSimplex.ofCube n t).weights i.succ := by
  exact fullSimplexEquivStdSimplex_symm_apply (Convexity.StdSimplex.ofCube n t) i

end CubeParameterization
end PaperLib.Geometry.DeRhamSimplexHodgeInterop
end
end
