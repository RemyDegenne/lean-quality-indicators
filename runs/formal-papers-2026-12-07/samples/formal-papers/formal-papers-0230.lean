public section

namespace Papers.arxiv_2110_01030

open Finset Filter Topology

open scoped ENNReal

namespace SSG

section SwitchAndOptimality

variable {V : Type*} [Fintype V] (G : SSG V)

theorem maxValue_bestImprovementOption_eq_sup' (σ : MaxStrategy G) {x : V}
    (hx : x ∈ G.switchSet σ) :
    G.maxValue σ (G.bestImprovementOption σ hx) =
      (G.improvementSet σ x).sup' (G.improvementSet_nonempty_of_mem_switchSet hx)
        (G.maxValue σ) :=
  (Finset.exists_mem_eq_sup' (G.improvementSet_nonempty_of_mem_switchSet hx)
    (G.maxValue σ)).choose_spec.2.symm

end SwitchAndOptimality
end SSG
end Papers.arxiv_2110_01030
end
