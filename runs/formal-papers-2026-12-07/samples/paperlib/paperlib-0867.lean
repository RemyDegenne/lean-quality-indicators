@[expose] public section

namespace AlgebraicTopology

open Bundle Matrix Metric Set Topology

local notation "OrthG " l:max => Matrix.orthogonalGroup (Fin l) ℝ

local notation "EuclidV " l:max => EuclideanSpace ℝ (Fin l)

local notation "EuclidS " l:max => sphere (0 : EuclideanSpace ℝ (Fin l)) 1

local notation "SOrthG " l:max => Matrix.specialOrthogonalGroup (Fin l) ℝ

section OrthogonalActions

variable {X : Type*} {l l₁ l₂ : ℕ}

@[simp, grind =] lemma orthogonalEuclideanIsometry_apply (g : OrthG l) (x : EuclidV l) :
    orthogonalEuclideanIsometry g x = Matrix.toEuclideanCLM (𝕜 := ℝ) g.1 x := rfl

end OrthogonalActions
end AlgebraicTopology
end
