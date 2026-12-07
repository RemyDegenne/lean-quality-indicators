@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set

open scoped ENNReal Topology Manifold ContDiff

namespace Complex

section InnerProductWitness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem isPlurisubharmonicOn_norm_sq :
    IsPlurisubharmonicOn (fun z : E ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) univ := by
  refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ
    (contDiff_norm_sq ℂ).contDiffOn).2 fun z _ v ↦ ?_
  have hneg := re_leviForm_neg_norm_sq z v
  change (TauCeti.leviForm (-(fun w : E ↦ ‖w‖ ^ 2)) z v v).re = -‖v‖ ^ 2 at hneg
  rw [TauCeti.leviForm_neg, LinearMap.neg_apply, LinearMap.neg_apply, Complex.neg_re,
    neg_inj] at hneg
  rw [hneg]
  exact sq_nonneg ‖v‖

end InnerProductWitness
end Complex
end
end
