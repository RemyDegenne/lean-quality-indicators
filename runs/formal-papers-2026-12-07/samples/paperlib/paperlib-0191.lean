@[expose] public section

open CategoryTheory MonoidalCategory Limits Topology

section ConvenientCartesianClosed

universe v v' t u

variable {ι : Type t} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]

section EscardoLawsonSimpsonClosed

variable [∀ i, LocallyCompactSpace (X i)] [∀ i j, IsGeneratedBy X (X i × X j)]

theorem ContinuousMap.generatedByCurryEquiv_def {Y Z T : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] [IsGeneratedBy X Z]
    (g : C(WithGeneratedByTopology X (Y × Z), T)) :
    ⇑(generatedByCurryEquiv (X := X) g) = WithGeneratedByTopology.equiv.symm ∘
      ContinuousMapGeneratedBy.curryEquiv
        (ContinuousMapGeneratedBy.comp ⟨g, g.continuous.continuousGeneratedBy⟩
          (WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy X (Y × Z))) := rfl

end EscardoLawsonSimpsonClosed
end ConvenientCartesianClosed
end
