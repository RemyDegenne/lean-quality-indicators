public section

noncomputable section

open Set TopologicalSpace AbstractSimplicialComplex PreAbstractSimplicialComplex

open scoped Topology Topology.Homotopy unitInterval

universe u v w

namespace Papers.arxiv_2208_06645

section Functoriality

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z]

theorem spanierGroupMap_eq_of_homotopicRel (n : ℕ) [NeZero n] {x₀ : X} {y₀ : Y} {f g : C(X, Y)}
    (hf : f x₀ = y₀) (hg : g x₀ = y₀) (hfg : f.HomotopicRel g {x₀}) :
    spanierGroupMap n f hf = spanierGroupMap n g hg := by
  ext a
  have heq : HomotopyGroup.mapHom (N := Fin n) f hf = HomotopyGroup.mapHom (N := Fin n) g hg :=
    HomotopyGroup.mapHom_eq_of_homotopicRel hf (mem_singleton x₀) hfg
  exact DFunLike.congr_fun heq a.1

end Functoriality
end Papers.arxiv_2208_06645
end
end
