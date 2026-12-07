@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

open scoped ENNReal NNReal

namespace HarmonicAnalysis

namespace ModulatedGroup

variable {G : Type*} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

section Basic

variable (M : ModulatedGroup G)

@[simp, grind =]
theorem splitEquiv_snd (g : G) :
    (M.splitEquiv g).2 = M.moduleHom g :=
  ContinuousMulEquiv.kerProdOfRightInverse_apply_snd _ _ _ _ g

end Basic
end ModulatedGroup
end HarmonicAnalysis
end
end
