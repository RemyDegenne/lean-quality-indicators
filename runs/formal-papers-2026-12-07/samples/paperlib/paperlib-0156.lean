public section

open Filter Function MeasureTheory Set

open scoped Topology

namespace ODE

section ShiftCovarianceAndFreePotential

theorem hillPhi_add_const {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 1) (c lam : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    hillPhi (fun t ↦ q t + c) (lam + c) x = hillPhi q lam x :=
  (hillPhi_add_const_pair hq c lam hx).1

end ShiftCovarianceAndFreePotential
end ODE
end
