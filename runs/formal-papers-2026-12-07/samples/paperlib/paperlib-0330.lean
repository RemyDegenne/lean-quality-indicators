public section

open CategoryTheory Filter Opposite TopologicalSpace Topology

open scoped ContDiff Manifold Matrix TauCeti.ComplexManifold

namespace AlgebraicGeometry.Kollar

attribute [local instance] Scheme.Analytification.globalSectionsAlgebra

noncomputable section

section ProjectiveEmbedding

@[simp]
theorem cpnToAnalytification_projectiveSubmanifoldMap {X : Scheme.{0}} [X.Over (Spec (.of ℂ))]
    {n : ℕ} (j : X ⟶ projectiveSpace ℂ n) [j.IsOver (Spec (.of ℂ))] (p : X.Analytification ℂ) :
    cpnToAnalytification n (projectiveSubmanifoldMap j p) = j.analytificationMap p :=
  cpnToAnalytification_cpnAnalytificationHomeomorph_symm n (j.analytificationMap p)

end ProjectiveEmbedding
end
end AlgebraicGeometry.Kollar
end
