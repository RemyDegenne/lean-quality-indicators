@[expose] public section

namespace Papers.arxiv_2609_05775

open scoped Pointwise

universe u

section FacesAndSupportingSubspaces

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

theorem cone_isFaceOf_iff_add_mem {K F : PointedCone ℝ W} (hFK : F ≤ K) :
    F.IsFaceOf K ↔ ∀ x ∈ K, ∀ y ∈ K, x + y ∈ F → x ∈ F ∧ y ∈ F := by
  constructor
  · intro hF x hx y hy hxy
    exact (hF.add_mem_iff_mem hx hy).1 hxy
  · intro h
    exact PointedCone.IsFaceOf.of_mem_of_add_mem_left hFK fun {x y} hx hy hxy =>
      (h x hx y hy hxy).1

end FacesAndSupportingSubspaces
end Papers.arxiv_2609_05775
end
