public section

namespace SimpleGraph

section CombOver

variable {V : Type*} {G' : SimpleGraph V} {G : G'.Subgraph}

theorem IsCombOver.combTooth_connected (_h : G'.IsCombOver G) (x : G.verts) :
    (G'.combTooth G x.1).Connected := G'.combTooth_connected G x.1

end CombOver
end SimpleGraph
end
