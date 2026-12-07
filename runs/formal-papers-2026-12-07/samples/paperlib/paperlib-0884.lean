public section

open Filter Set Topology

open scoped MatrixGroups OnePoint Real

namespace PaperLib.Geometry.HyperbolicPolyhedra

open HyperbolicSurface TauCeti.Polylog

theorem giesekingConstant_eq_two_mul_lobachevsky_pi_div_six :
    giesekingConstant = 2 * lobachevsky (Real.pi / 6) := by
  rw [giesekingConstant_def, two_mul_lobachevsky_pi_div_six_eq]

end PaperLib.Geometry.HyperbolicPolyhedra
end
