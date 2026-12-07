@[expose] public section

noncomputable section

open Complex Function MeasureTheory Set

open scoped Matrix Pointwise Real Topology

namespace UnitaryShimura.OrbitalFourier

theorem siegelHermitianUnipotent_fin2_offDiag :
    siegelHermitianUnipotent (fun p : Fin 2 × Fin 2 => if p = (0, 1) then 2 else 4) 0 1 =
      1 + 2 * Complex.I := by
  simp [siegelHermitianUnipotent]
  ring_nf

end UnitaryShimura.OrbitalFourier
end
end
