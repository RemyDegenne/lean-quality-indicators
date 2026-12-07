public section

namespace SimpleGraph

section ContractCompl

variable {V : Type*} {G T : SimpleGraph V}

theorem IsTree.uniquePath_contractCompl_edges (hT : T.IsTree) (E₀ : Finset (Sym2 V))
    [DecidablePred (· ∈ E₀)] (a b : V) :
    ((hT.isTree_contractCompl E₀).uniquePath
        ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk a)
        ((T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk b)).edges =
      ((hT.uniquePath a b).edges.filter (· ∈ E₀)).map
        (Sym2.map (T.deleteEdges (E₀ : Set (Sym2 V))).connectedComponentMk) := by
  classical
  let H := T.deleteEdges (E₀ : Set (Sym2 V))
  let q := H.connectedComponentMk
  let hTc := hT.isTree_contractCompl E₀
  let p := hT.uniquePath a b
  let Q := Walk.projectContractCompl hT E₀ p
  have hQ_edges : Q.edges = (p.edges.filter (· ∈ E₀)).map (Sym2.map q) :=
    Walk.edges_projectContractCompl hT E₀ p
  have hnodup_filt : (p.edges.filter (· ∈ E₀)).Nodup :=
    (Walk.edges_nodup_of_support_nodup (hT.uniquePath_isPath a b).support_nodup).filter _
  have hnodup_Q : Q.edges.Nodup := by
    rw [hQ_edges]
    refine hnodup_filt.map_on fun e₁ he₁ e₂ he₂ heq ↦ ?_
    rw [List.mem_filter] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        have h1 : T.Adj u₁ v₁ := p.adj_of_mem_edges he₁.1
        have h2 : T.Adj u₂ v₂ := p.adj_of_mem_edges he₂.1
        have he₁' : s(u₁, v₁) ∈ E₀ := of_decide_eq_true he₁.2
        have he₂' : s(u₂, v₂) ∈ E₀ := of_decide_eq_true he₂.2
        simp only [Sym2.map_mk] at heq
        rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · obtain ⟨rfl, rfl⟩ :=
            hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq E₀ h1 he₁' h2 hu.symm hv.symm
          rfl
        · obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_connectedComponentMk_deleteEdges_eq
            E₀ h2.symm (Sym2.eq_swap ▸ he₂') h1 hu hv
          exact Sym2.eq_swap
  have hQ_path : Q.IsPath :=
    (hTc.isAcyclic.isPath_iff_isChain Q).mpr hnodup_Q.isChain
  rw [← hTc.uniquePath_eq_of_isPath hQ_path]
  convert hQ_edges

end ContractCompl
end SimpleGraph
end
