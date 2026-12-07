open Cardinal Filter Function MeasureTheory PiNat Set Topology

public section

namespace PaperLib.SetTheory.BorelEquivalence

universe u v

section DisjointUnion

theorem isBorel_sigmaEquiv {ι : Type u} [Countable ι] {X' : ι → Type v}
    [∀ i, MeasurableSpace (X' i)] {E : ∀ i : ι, Setoid (X' i)}
    (hE : ∀ i : ι, (E i).IsBorel) :
    (sigmaEquiv E).IsBorel := by
  have hgraph : {p : (Σ i, X' i) × (Σ i, X' i) | sigmaEquiv E p.1 p.2} =
      ⋃ i : ι, Prod.map (Sigma.mk i) (Sigma.mk i) '' {q : X' i × X' i | E i q.1 q.2} := by
    ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image, Prod.exists, Prod.map_apply]
    constructor
    · rintro ⟨h, hxy⟩
      dsimp only at h
      subst h
      exact ⟨i, x, y, hxy, rfl⟩
    · rintro ⟨k, x', y', hx'y', hmk⟩
      rcases Prod.ext_iff.mp hmk with ⟨h1, h2⟩
      have hki : k = i := congrArg Sigma.fst h1
      subst hki
      have hkj : k = j := congrArg Sigma.fst h2
      subst hkj
      have hx' : x' = x := eq_of_heq (Sigma.ext_iff.mp h1).2
      have hy' : y' = y := eq_of_heq (Sigma.ext_iff.mp h2).2
      subst hx'
      subst hy'
      exact ⟨rfl, hx'y'⟩
  rw [Setoid.isBorel_iff, hgraph]
  refine MeasurableSet.iUnion fun i ↦ ?_
  have hemb :=
    (measurableEmbedding_sigmaMk (X' := X') i).prodMap (measurableEmbedding_sigmaMk (X' := X') i)
  exact hemb.measurableSet_image.mpr (hE i).measurableSet_setOf

end DisjointUnion
end PaperLib.SetTheory.BorelEquivalence
end
