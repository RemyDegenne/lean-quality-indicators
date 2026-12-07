public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Real Set Topology

open scoped ENNReal

section PeriodicSymmRearr

theorem integral_sq_periodicSymmRearr {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ x in Set.Icc (-Real.pi) Real.pi, (periodicSymmRearr f x) ^ 2 =
      ∫ x in Set.Icc (-Real.pi) Real.pi, (f x) ^ 2 :=
  (integral_eq_of_equimeasurable hf (periodicSymmRearr_continuous hf)
    (periodicSymmRearr_equimeasurable hf)).2

end PeriodicSymmRearr
end MeasureTheory
end
end
