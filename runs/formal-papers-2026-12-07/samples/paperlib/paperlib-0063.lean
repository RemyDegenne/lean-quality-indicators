@[expose] public section

open Filter Set Topology

open scoped InnerProductSpace

namespace RayleighEnvelope

section DenseCore

variable {W : Type*} [TopologicalSpace W]

lemma subset_closure_rayleighDomain_of_subset_closure {M : W → ℝ} {D S : Set W}
    (hDS : D ⊆ S) (hdense : S ⊆ closure D) (hM : ContinuousOn M S) :
    rayleighDomain M S ⊆ closure (rayleighDomain M D) := by
  intro w ⟨hwS, hMw⟩
  rw [mem_closure_iff]
  intro U hU hwU
  have hnhds : {v : W | 0 < M v} ∈ 𝓝[S] w := hM w hwS (Ioi_mem_nhds hMw)
  rcases mem_nhdsWithin.mp hnhds with ⟨V, hV, hwV, hSV⟩
  rcases mem_closure_iff.mp (hdense hwS) (U ∩ V) (hU.inter hV) ⟨hwU, hwV⟩ with
    ⟨d, ⟨hdU, hdV⟩, hdD⟩
  exact ⟨d, hdU, hdD, hSV ⟨hdV, hDS hdD⟩⟩

end DenseCore
end RayleighEnvelope
end
