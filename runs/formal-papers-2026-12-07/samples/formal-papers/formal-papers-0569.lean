public section

namespace Papers.arxiv_1410_8328

open SimpleGraph

section DomSequencesAndCompactness

variable {V : Type*}

lemma IsDomPartition.insert_extPrivateNeighborFinset_subset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {X : Finset V} {x : Fin k → V} {D : Fin k → Finset V}
    (hP : IsDomPartition G X x D) (i : Fin k) :
    insert (x i) (G.extPrivateNeighborFinset (x i) X) ⊆ D i := by
  intro u hu; rw [Finset.mem_insert, mem_extPrivateNeighborFinset] at hu
  rcases hu with rfl | ⟨huX, _, hpriv⟩
  · exact hP.2.2.2.2.1 i
  · obtain ⟨j, huj⟩ := hP.2.2.2.2.2.2.2.1 u
    by_cases hij : j = i
    · exact hij ▸ huj
    · exact absurd (hP.2.2.2.2.2.1 j u huj fun h ↦ huX (h ▸ hP.apply_mem j)).2
        (hpriv (x j) (hP.apply_mem j) (hP.2.2.1.ne hij))

end DomSequencesAndCompactness
end Papers.arxiv_1410_8328
end
