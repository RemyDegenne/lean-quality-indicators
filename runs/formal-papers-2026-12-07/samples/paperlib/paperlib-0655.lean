@[expose] public section

open Matrix

open scoped BigOperators InnerProductSpace Matrix

namespace SimpleGraph

namespace OrthogonalConnection

section WalkHolonomy

variable {V : Type*} {G : SimpleGraph V} {d : ℕ}

@[simp, grind =] lemma walkAct_append (σ : G.OrthogonalConnection d) {u v w : V} (p : G.Walk u v)
    (q : G.Walk v w) (x : EuclideanSpace ℝ (Fin d)) :
    σ.walkAct (p.append q) x = σ.walkAct p (σ.walkAct q x) := by
  rw [walkAct_def, walkProd_append, toEuclideanLin_mul_orthogonalGroup, ← walkAct_def,
    ← walkAct_def]

end WalkHolonomy
end OrthogonalConnection
end SimpleGraph
end
