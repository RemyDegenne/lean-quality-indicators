public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Asymptotics Set

open scoped Topology Finset ENNReal NNReal Asymptotics

lemma sumPairsMap_preimage_triCone : sumPairsMap ⁻¹' triCone = posOctant := by
  ext v
  have ⟨h0, h1, h2⟩ := sumPairsMap_eval v
  simp only [mem_preimage, triCone_def, posOctant_def, mem_ofPred_eq, h0, h1, h2, forall_fin_three]
  exact ⟨fun ⟨_, _, _, ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨ha, hb, hc⟩ ↦ ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩⟩

end Papers.arxiv_2212_08462
end
