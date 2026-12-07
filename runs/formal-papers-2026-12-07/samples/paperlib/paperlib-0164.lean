@[expose] public section

open Finset Function

namespace SimpleGraph

section ApexCone

theorem degree_apexCone_some {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    (apexCone G).degree (some x) = G.degree x + 1 := by
  classical
  have hset : (apexCone G).neighborFinset (some x) =
      insert none ((G.neighborFinset x).map ⟨Option.some, Option.some_injective V⟩) := by
    ext z; rw [mem_neighborFinset]; cases z <;> simp [apexCone]
  rw [← card_neighborFinset_eq_degree, hset, card_insert_of_notMem (by simp), card_map,
    card_neighborFinset_eq_degree]

end ApexCone
end SimpleGraph
end
