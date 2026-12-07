public section

noncomputable section

open Function Set

universe u v w

namespace SymbolicDynamics.FullShift

section FollowerSetGraph

theorem Subshift.IsSofic.presentedShift_followerSetGraph_eq {A : Type u} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] {Y : Subshift A ℤ} (hY : Y.IsSofic) :
    @LabeledGraph.presentedShift _ _ _ _ _ hY.finite_followerSetEdge _ _
      (followerSetGraph (Y : Set (ℤ → A))) = Y := by
  have _ : Finite (FollowerSetVertex (Y : Set (ℤ → A))) := hY.finite_followerSetVertex
  exact presentedShift_followerSetGraph Y

end FollowerSetGraph
end SymbolicDynamics.FullShift
end
end
