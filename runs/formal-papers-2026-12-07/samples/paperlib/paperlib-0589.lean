@[expose] public section

open scoped Matrix

namespace SimpleGraph

section BiregularBipartite

variable {V : Type*}

@[simp, grind =]
theorem bipartiteIncidenceMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : G.Coloring (Fin 2)) (x : {x : V // col x = 0}) (y : {y : V // col y = 1}) :
    bipartiteIncidenceMatrix G col x y = if G.Adj x.1 y.1 then 1 else 0 := rfl

end BiregularBipartite
end SimpleGraph
end
