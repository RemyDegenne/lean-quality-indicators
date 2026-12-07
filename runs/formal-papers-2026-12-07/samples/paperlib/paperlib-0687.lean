@[expose] public section

open Set TopologicalSpace Topology

open scoped Cardinal

namespace AlgebraicGeometry

section Bridge

variable {K σ : Type*} [Field K]

theorem affineZariskiTopology_eq_induced_pointToPoint :
    affineZariskiTopology K σ =
      TopologicalSpace.induced (MvPolynomial.pointToPoint (k := K) (K := K)) inferInstance := by
  refine TopologicalSpace.ext_iff.2 fun U ↦ ?_
  rw [← @isClosed_compl_iff _ (affineZariskiTopology K σ),
    ← @isClosed_compl_iff _ (TopologicalSpace.induced _ inferInstance),
    isClosed_affineZariski_iff, isClosed_induced_iff]
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨PrimeSpectrum.zeroLocus (I : Set _), PrimeSpectrum.isClosed_zeroLocus _,
      (preimage_pointToPoint_zeroLocus_ideal I).trans hI⟩
  · rintro ⟨T, hT, hTU⟩
    obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal T).1 hT
    exact ⟨I, (preimage_pointToPoint_zeroLocus_ideal I).symm.trans hTU⟩

end Bridge
end AlgebraicGeometry
end
