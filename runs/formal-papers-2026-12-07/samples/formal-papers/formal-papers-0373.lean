@[expose] public section

namespace Papers.arxiv_2305_19940

open Electromagnetism Filter MeasureTheory Matrix Optimization ProbabilityTheory Real Set
  TopologicalSpace TauCeti TauCeti.Probability

open scoped BigOperators Distributions ENNReal InnerProductSpace MatrixOrder NNReal
  RealInnerProductSpace Topology

section Section41TargetsAndCalculus

section OneStepCircularProperties

variable {Nc Ns : ℕ}

theorem contDiff_mrxiSeqCircularPostCov (ω : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {x : Fin Nc → EuclideanSpace ℝ (Fin 2)} (hx : ∀ j, ‖x j‖ ≤ ρ)
    (s σ : Fin Ns → EuclideanSpace ℝ (Fin 2))
    {Γ_prev : Matrix (Fin Nc) (Fin Nc) ℝ} {Γ_noise : Matrix (Fin Ns) (Fin Ns) ℝ}
    (hΓ_prev : Γ_prev.PosDef) (hΓ_noise : Γ_noise.PosDef) :
    let _ := Matrix.normedAddCommGroup (m := Fin Nc) (n := Fin Nc) (α := ℝ)
    let _ := Matrix.normedSpace (R := ℝ) (m := Fin Nc) (n := Fin Nc) (α := ℝ)
    ContDiff ℝ ⊤ (mrxiSeqCircularPostCov ω ρ x s σ Γ_prev Γ_noise) := by
  let _ : NormedAddCommGroup (Matrix (Fin Nc) (Fin Nc) ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin Nc) (Fin Nc) ℝ) := Matrix.normedSpace
  rw [funext (mrxiSeqCircularPostCov_def ω ρ x s σ Γ_prev Γ_noise)]; simp only [mrxiSeqPostCov_def]
  exact contDiff_bayesLinearPostCov (contDiff_mrxiSingleMatrix_angular ω hρ hx s σ) hΓ_prev hΓ_noise

end OneStepCircularProperties
end Section41TargetsAndCalculus
end Papers.arxiv_2305_19940
end
