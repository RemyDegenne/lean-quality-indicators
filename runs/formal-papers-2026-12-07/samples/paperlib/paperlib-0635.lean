public section

namespace HyperbolicGeometry

open Set

open PaperLib.EuclideanGeometry
  (rot90 rot90_apply_zero rot90_apply_one inner_rot90_eq_det inner_rot90_self inner_rot90_comm)

open TauCeti (hyperboloid)

open PaperLib.Geometry.Hyperbolic

open TauCeti.Hyperboloid (hyperboloidDist hyperboloidAngle IsNoncollinearTriple)

open PaperLib.Geometry.Hyperbolic

open scoped InnerProductSpace

namespace HyperbolicTriangulation

theorem finite_vertices_inter_closedBall (T : HyperbolicTriangulation)
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hsub : Metric.closedBall c r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (T.vertices ∩ Metric.closedBall c r).Finite :=
  ((T.finite_faces_inter_closedBall hsub).biUnion fun t _ ↦ t.finite_toSet).subset
    fun x ⟨hxV, hxc⟩ ↦ let ⟨t, ht, hxt⟩ := (T.mem_vertices_iff x).mp hxV
      Set.mem_biUnion ⟨ht, ⟨x, subset_convexHull ℝ (t : Set E₂) hxt, hxc⟩⟩ hxt

end HyperbolicTriangulation
end HyperbolicGeometry
end
