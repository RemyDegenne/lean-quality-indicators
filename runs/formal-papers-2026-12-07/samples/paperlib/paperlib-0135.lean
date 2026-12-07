open MeasureTheory Filter Topology

open scoped ENNReal Matrix

public section

namespace ConservationLaw

section ShockProfilesAndLiu

section ViscousShockProfileAPI

variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {B : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  {uMinus uPlus : EuclideanSpace ℝ (Fin n)} {lam : ℝ} {Φ : ℝ → EuclideanSpace ℝ (Fin n)}

theorem IsViscousShockProfile.ode_eq (h : IsViscousShockProfile f B uMinus uPlus lam Φ) (ξ : ℝ) :
    matrixAct (B (Φ ξ)) (deriv Φ ξ) = f (Φ ξ) - f uMinus - lam • (Φ ξ - uMinus) := h.2.2.2.2 ξ

end ViscousShockProfileAPI
end ShockProfilesAndLiu
end ConservationLaw
end
