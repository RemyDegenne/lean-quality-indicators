public section

namespace Papers.arxiv_2506_14333

open MeasureTheory

open scoped Braconnier ENNReal NNReal

section CompactGroupOperators

section CompactAdditive

variable {Ω G : Type*} [MeasurableSpace Ω] [AddGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure Ω}
  {ν : Measure G} [ν.IsAddHaarMeasure]

theorem coeFn_hausdorffCompactAddGroupOpCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : Ω → ℂ}
    (hΦ : Measurable Φ) (hΦ_int : Integrable Φ μ) {A : Ω → (G ≃ₜ+ G)}
    (hA_joint : Measurable (Function.uncurry fun u x ↦ A u x)) (f : Lp ℂ p ν) :
    hausdorffCompactAddGroupOpCLM hΦ hΦ_int hA_joint f =ᵐ[ν]
      hausdorffOneVarOp Φ (fun u x ↦ A u x) μ f :=
  coeFn_hausdorffOneVarOpCLM hΦ hA_joint (agreesWeaklyWith_compact_add A)
    (hausdorffOneVarNorm_const_one_lt_top hΦ hΦ_int p) f

end CompactAdditive
end CompactGroupOperators
end Papers.arxiv_2506_14333
end
