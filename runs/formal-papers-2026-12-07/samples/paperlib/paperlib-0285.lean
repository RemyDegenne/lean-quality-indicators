@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Matrix Topology

namespace CStarAlgebra

section TorusIdentification

theorem twistedGroupCStarTorusHom_gen {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℝ}
    (hθ : θ.IsAlternating) (j : Fin n) :
    twistedGroupCStarTorusHom hθ (torusGen n θ j : TorusModel n θ) =
      (twistedLeftRegular (torusCocycle θ) (torusLatticeGen j) : _) :=
  Classical.choose_spec (torusModel_exists_lift hθ
    (fun i : Fin n ↦ twistedLeftRegular (torusCocycle θ) (torusLatticeGen i))
    (twistedLeftRegular_torus_isTwistedUnitaryFamily hθ)) j

end TorusIdentification
end CStarAlgebra
end
