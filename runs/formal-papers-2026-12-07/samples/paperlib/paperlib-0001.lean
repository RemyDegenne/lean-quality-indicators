public section

open scoped BigOperators

namespace SimpleGraph

section Witnesses

theorem sum_finpartition_prod_ursellSum_top_fin_two :
    ∑ P : Finpartition (Finset.univ : Finset (Fin 2)),
      ∏ B ∈ P.parts,
        PaperLib.SimpleGraph.ursellSum ((⊤ : SimpleGraph (Fin 2)).induce (B : Set (Fin 2))) =
      0 := by
  classical
  rw [sum_finpartition_prod_ursellSum]
  have hne : (⊤ : SimpleGraph (Fin 2)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    rw [h] at hadj
    exact hadj
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

end Witnesses
end SimpleGraph
end
