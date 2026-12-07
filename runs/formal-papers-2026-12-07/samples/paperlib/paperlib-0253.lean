public section

namespace EuclideanGeometry

open scoped EuclideanSpace

section PlanarGeneric

@[simp, grind =] theorem planarReflectY_apply_one (p : EuclideanSpace ℝ (Fin 2)) :
    planarReflectY p 1 = -p 1 := by
  simp [planarReflectY_def]

end PlanarGeneric
end EuclideanGeometry
end
