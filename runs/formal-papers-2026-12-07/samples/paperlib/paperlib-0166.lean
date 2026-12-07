public section

open Filter Topology Polynomial

open scoped Matrix

namespace PaperLib.Matrix

open _root_.Matrix

section ResolventDefs

variable {ι K R : Type*} [Fintype ι] [DecidableEq ι]

theorem scalarResolvent_map_of_fieldHom {L : Type*} [Field K] [Field L]
    (φ : K →+* L) (A : Matrix ι ι K) (ζ : K) :
    scalarResolvent (A.map φ) (φ ζ) = (scalarResolvent A ζ).map φ := by
  rw [scalarResolvent_def, scalarResolvent_def, inv_def, inv_def,
    show φ ζ • (1 : Matrix ι ι L) - A.map φ = φ.mapMatrix (ζ • (1 : Matrix ι ι K) - A) by
      ext i j; by_cases hij : i = j <;> simp [hij], ← RingHom.map_det, ← RingHom.map_adjugate]
  ext i j; simp [Ring.inverse_eq_inv']

end ResolventDefs
end PaperLib.Matrix
end
