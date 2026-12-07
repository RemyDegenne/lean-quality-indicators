@[expose] public section

open Set Filter Function Topology TopologicalSpace

open scoped ENNReal NNReal symmDiff Topology unitInterval

namespace MeasureTheory

section ProductClassesAndAtomlessIso

section AtomlessStandardBorelIso

theorem exists_measureAlgebraIso_of_standardBorel_nullSingleton {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [StandardBorelSpace Ω₁] [MeasurableSpace Ω₂] [StandardBorelSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [NullSingletonClass μ₁] [NullSingletonClass μ₂] :
    Nonempty (MeasureAlgebraIso μ₁ μ₂) := by
  obtain ⟨e⟩ := exists_mod0MeasureIso_of_standardBorel_nullSingleton μ₂ μ₁
  exact ⟨MeasureAlgebraIso.ofMod0MeasureIso e⟩

end AtomlessStandardBorelIso
end ProductClassesAndAtomlessIso
end MeasureTheory
end
