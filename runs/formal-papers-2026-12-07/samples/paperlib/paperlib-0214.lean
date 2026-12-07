public section

namespace FiniteElement

open MeasureTheory Set

open PaperLib.FiniteElement

section SquareDomainAndMesh

theorem mem_uniformSquareMesh_iff (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) {K : Affine.Triangle ℝ TaylorHood.Vec2} :
    K ∈ uniformSquareMesh a hL N hN ↔
      ∃ T ∈ TaylorHood.uniformTriMesh N hN, squareScaleTri a hL T = K := by
  exact Finset.mem_map

end SquareDomainAndMesh
end FiniteElement
end
