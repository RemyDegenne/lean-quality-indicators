namespace SimpleGraph

public section

lemma common_neighbors_card_ge {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    G.crossDegree S u + G.crossDegree S v ≤
      S.card + (S.filter fun w ↦ G.Adj u w ∧ G.Adj v w).card := by
  classical
  have hunion : (S.filter fun w ↦ G.Adj u w).card + (S.filter fun w ↦ G.Adj v w).card =
      ((S.filter fun w ↦ G.Adj u w) ∪ (S.filter fun w ↦ G.Adj v w)).card +
        ((S.filter fun w ↦ G.Adj u w) ∩ (S.filter fun w ↦ G.Adj v w)).card :=
    (Finset.card_union_add_card_inter _ _).symm
  have hu_le : ((S.filter fun w ↦ G.Adj u w) ∪ (S.filter fun w ↦ G.Adj v w)).card ≤ S.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter : (S.filter fun w ↦ G.Adj u w) ∩ (S.filter fun w ↦ G.Adj v w) =
      S.filter fun w ↦ G.Adj u w ∧ G.Adj v w := by
    ext w; simp [Finset.mem_inter, Finset.mem_filter]; tauto
  have hdu : (S.filter fun w ↦ G.Adj u w).card = G.crossDegree S u := by
    rw [crossDegree_def]; congr 1
  have hdv : (S.filter fun w ↦ G.Adj v w).card = G.crossDegree S v := by
    rw [crossDegree_def]; congr 1
  rw [hinter, hdu, hdv] at hunion; omega

end
end SimpleGraph
