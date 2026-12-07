public section

open Filter Function Module Set Topology

open scoped ContDiff Manifold Topology

namespace Manifold

section SliceCalculus

variable {E_X H_X X E_A H_A A E_Y H_Y Y : Type*}
  [NormedAddCommGroup E_X] [NormedSpace ℝ E_X]
  [TopologicalSpace H_X] {I_X : ModelWithCorners ℝ E_X H_X}
  [TopologicalSpace X] [ChartedSpace H_X X]
  [NormedAddCommGroup E_A] [NormedSpace ℝ E_A]
  [TopologicalSpace H_A] {I_A : ModelWithCorners ℝ E_A H_A}
  [TopologicalSpace A] [ChartedSpace H_A A]
  [NormedAddCommGroup E_Y] [NormedSpace ℝ E_Y]
  [TopologicalSpace H_Y] {J : ModelWithCorners ℝ E_Y H_Y}
  [TopologicalSpace Y] [ChartedSpace H_Y Y]

theorem transversalityDefectAt_le_parametricSliceMap [FiniteDimensional ℝ E_Y]
    {U : TopologicalSpace.Opens (X × A)} {F : U → Y} {Z : Set Y} {u : U}
    (hF : MDifferentiableAt (I_X.prod I_A) J F u) :
    transversalityDefectAt (I_X.prod I_A) J F Z u ≤
      transversalityDefectAt I_X J (parametricSliceMap F u.1.2) Z ⟨u.1.1, u.2⟩ := by
  by_cases huZ : F u ∈ Z
  · rw [transversalityDefectAt_of_mem huZ,
      transversalityDefectAt_of_mem (by simpa only [parametricSliceMap_apply] using huZ)]
    have hle : LinearMap.range
          (mfderiv I_X J (parametricSliceMap F u.1.2) ⟨u.1.1, u.2⟩).toLinearMap ≤
        LinearMap.range (mfderiv (I_X.prod I_A) J F u).toLinearMap := by
      rintro _ ⟨v, rfl⟩
      refine ⟨(v, 0), ?_⟩
      exact (mfderiv_parametricSliceMap_apply (I_X := I_X) (I_A := I_A) (J := J)
        (x := ⟨u.1.1, u.2⟩) hF v).symm
    exact Nat.sub_le_sub_left (Submodule.finrank_mono (sup_le_sup_right hle _)) _
  · rw [transversalityDefectAt_eq_zero_of_notMem huZ]
    exact Nat.zero_le _

end SliceCalculus
end Manifold
end
