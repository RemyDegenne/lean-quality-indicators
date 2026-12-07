public section

noncomputable section

open Metric Module Set Topology

open scoped Quaternion Topology.Homotopy ContinuousMap RealInnerProductSpace

namespace PaperLib.AlgebraicTopology.Sphere

section OctonionicHopf

@[simp, grind =]
theorem euclideanFin16EquivOctonionFin2_symm_apply_castAdd
    (v : PiLp 2 (fun _ : Fin 2 ↦ TauCeti.DivisionOctonionReal)) (i : Fin 8) :
    euclideanFin16EquivOctonionFin2.symm v (Fin.castAdd 8 i) =
      TauCeti.DivisionOctonionReal.linearIsometryEquivTuple (v 0) i :=
  doubleJoinCoords_castAdd TauCeti.DivisionOctonionReal.linearIsometryEquivTuple v i

end OctonionicHopf
end PaperLib.AlgebraicTopology.Sphere
end
end
