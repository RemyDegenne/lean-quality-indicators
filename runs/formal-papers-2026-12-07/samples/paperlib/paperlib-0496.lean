public section

open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory.RoughPathSewing

section YoungIntegration

section YoungCore

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem youngIntegral_const_left (L : V →L[ℝ] F) (X : ℝ → V) (s t : ℝ) :
    RoughPath.youngIntegral (fun _ ↦ L) X (s, t) = L (X t - X s) := by
  have hg : RoughPath.youngGerm (fun _ ↦ L) X = RoughPath.chordalIncrement (fun r ↦ L (X r)) := by
    ext ⟨u, v⟩; simp [map_sub]
  rw [RoughPath.youngIntegral_apply, hg, RoughPath.sewingMap_chordalIncrement, ← map_sub]

end YoungCore
end YoungIntegration
end PaperLib.ProbabilityTheory.RoughPathSewing
end
