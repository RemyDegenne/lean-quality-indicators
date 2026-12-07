public section

namespace Papers.arxiv_2405_13184

open Polynomial

open scoped QuadraticAlgebra

section RecurrenceTheorem

variable {R : Type*} [CommRing R]

theorem isSolution_genTribPolySpinor_comp (r s t a b c : R[X]) (k : Fin 2) :
    ((genTribRec r s t).map (algebraMap R[X] (SplitComplex R[X]))).IsSolution
      (fun n ↦ genTribPolySpinor r s t a b c n k) :=
  isSolution_genTribSpinor_comp r s t a b c k

end RecurrenceTheorem
end Papers.arxiv_2405_13184
end
