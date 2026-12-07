public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace Set Topology

namespace NumberField.AdelicAnalysis

section IdelicFundamentalDomain

variable {K : Type*} [Field K] [NumberField K]

theorem one_mem_idelicFundamentalDomainOf
    (b : Module.Basis (Fin (NumberField.Units.rank K)) ℤ
      (Additive ((𝓞 K)ˣ ⧸ NumberField.Units.torsion K)))
    (v₀ : InfinitePlace K) {g : ClassGroup (𝓞 K) → normOneIdeles K} (hg1 : g 1 = 1) :
    (1 : normOneIdeles K) ∈ idelicFundamentalDomainOf b v₀ g :=
  one_mem_idelicDomainOf (one_mem_archFundamentalDomainOf b v₀) hg1

end IdelicFundamentalDomain
end NumberField.AdelicAnalysis
end
end
