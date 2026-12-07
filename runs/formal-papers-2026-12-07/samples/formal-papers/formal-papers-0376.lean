public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set

open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section StructuralSets

variable (n : ℕ)

variable {n}

lemma isStructuralAmbiguitySet_def (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsStructuralAmbiguitySet S =
      (S ⊆ M2 n ∧ ∀ Q ∈ S, ∀ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
        A.PosSemidef → Q.map (fun x ↦ A.toEuclideanLin x + b) ∈ S) :=
  rfl

end StructuralSets
end Papers.arxiv_2112_09959
end
end
