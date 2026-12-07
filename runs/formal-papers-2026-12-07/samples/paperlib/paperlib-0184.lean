public section

open scoped Finset

namespace SimpleGraph

section GlobalComparisons

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem hyperbolicSomborIndex_eq_card_edgeFinset_mul_sqrt_two_iff :
    G.hyperbolicSomborIndex = (#G.edgeFinset : ℝ) * Real.sqrt 2 ↔
      ∀ u v, G.Adj u v → G.degree u = G.degree v := by
  rw [hyperbolicSomborIndex_def]
  exact G.card_mul_eq_edgeDegreeSum_iff_of_le_hso _
    (fun _ _ h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos_hso h; sqrt_two_le_hyperbolicSomborWeight hu hv)
    fun u v h ↦ let ⟨hu, hv⟩ := G.adj_degree_pos_hso h
      (hyperbolicSomborWeight_eq_sqrt_two_iff hu hv).trans Nat.cast_inj

end GlobalComparisons
end SimpleGraph
end
