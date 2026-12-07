@[expose] public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix ProbabilityTheory SimpleGraph

open scoped Topology

section TreeBallIsomorphisms

theorem ballGraph_pinned_magnetization_minus_of_isTree {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {N : ℕ} {G : SimpleGraph (VertexSet α N)}
    (hG : IsKRegularGraph k α N G) (hsym : ∀ x y, k x y ≠ 0 ↔ k y x ≠ 0)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβsym : ∀ x y, β x y = β y x) (h : Fin n → ℝ)
    (i : VertexSet α N) {t : ℕ} (ht : 2 ≤ t) (hTree : (ballGraph G i t).IsTree) :
    isingPinnedExpect (graphCouplingMatrix (Sigma.fst ∘ Subtype.val) (ballGraph G i t) β)
        (fun v ↦ h v.1.1) (ballBoundary G i t) false
        (isingSpinProd {⟨i, self_mem_ballVerts G i t⟩}) =
      rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊥) (t - 1)) i.1 := by
  obtain ⟨e, heRoot, heCls, heB⟩ := exists_iso_kRegTree_ballGraph hG i t hTree
  rw [← kRegTree_pinned_magnetization_minus k hsym β hβsym h ht i.1]
  exact (isingPinnedExpect_graph_iso e heCls β h (fun v ↦ (heB v).symm) false
    (fun σ ↦ by simp [heRoot])).symm

end TreeBallIsomorphisms
end Papers.arxiv_2403_14307
end
