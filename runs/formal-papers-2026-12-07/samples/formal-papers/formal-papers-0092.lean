public section

noncomputable section

open Complex Matrix

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2403_19660

section NoisySamplingDefs

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

variable [Fintype κ] [DecidableEq κ]

theorem norm_noisyInterpRecovery_sub_eq_recoveryMatrix {D : Matrix κ ι ℂ} {O : unitaryGroup ι ℂ}
    {F : Finset ι} (hD : IsQualifiedSampling D O F) {x : EuclideanSpace ℂ ι}
    (hx : x ∈ bandlimitedSubspace O F) (e : EuclideanSpace ℂ κ) :
    ‖noisyInterpRecovery (recoveryMatrix D O F) D x e - x‖ =
      ‖(recoveryMatrix D O F).toEuclideanLin e‖ := by
  rw [noisyInterpRecovery_eq_add hD hx e, add_sub_cancel_left]

end NoisySamplingDefs
end Papers.arxiv_2403_19660
end
end
