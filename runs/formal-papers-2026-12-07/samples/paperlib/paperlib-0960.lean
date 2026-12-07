public section

open Filter Topology

open ContinuousLinearMap (comp_apply flip_apply proj_apply coe_fst' coe_snd')

open scoped ContDiff

namespace Manifold

namespace PointVectorField

variable {m : ℕ}

section Simp

variable (c : ℝ) (X Y : PointVectorField m) (s : ℝ) (x : Fin m → ℝ)

lemma smul_xi : (c • X).xi s x = c * X.xi s x := by rfl

end Simp
end PointVectorField
end Manifold
end
