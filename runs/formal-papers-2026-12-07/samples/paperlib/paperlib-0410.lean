@[expose] public section

open scoped Finset Matrix

namespace Hypergraph

section PrincipalEigenpairs

variable {V : Type*}

section FintypePrincipal

variable [Fintype V]

theorem principalEigenvec_comp_perm [Nonempty V] {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected)
    (σ : Equiv.Perm V) (hσ : ∀ e : Set V, σ '' e ∈ E(H) ↔ e ∈ E(H)) (v : V) :
    H.principalEigenvec k (σ v) = H.principalEigenvec k v := by
  let y : V → ℝ := H.principalEigenvec k
  let z : V → ℝ := fun u ↦ y (σ u)
  have hy_sph := H.principalEigenvec_mem_unitSphereNonneg hk
  have hz_sph : z ∈ Hypermatrix.unitSphereNonneg k V :=
    ⟨fun u ↦ hy_sph.1 (σ u),
      (Fintype.sum_equiv σ (fun u ↦ y (σ u) ^ k) (fun u ↦ y u ^ k)
        fun _ ↦ rfl).trans hy_sph.2⟩
  have hz_pos : z ∈ Hypermatrix.posOrthant V :=
    fun u ↦ H.principalEigenvec_pos hk hV hU hConn (σ u)
  have hadj : ∀ m : Fin k → V, H.adjTensor k (σ ∘ m) = H.adjTensor k m := fun m ↦ by
    classical
    simp only [adjTensor_apply, Set.range_comp, hσ]
  have hz_eig : (H.adjTensor k).IsEigenvector (H.spectralRadius k) z := by
    refine ⟨fun hz0 ↦ (H.isEigenvector_principalEigenvec hk).1
      (funext fun u ↦ by simpa [z] using congrFun hz0 (σ.symm u)), funext fun u ↦ ?_⟩
    have hcon := congrFun (H.isEigenvector_principalEigenvec hk).2 (σ u)
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hcon ⊢
    cases k with
    | zero => omega
    | succ m =>
      simp only [Hypermatrix.contract_apply_succ] at hcon ⊢
      refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ σ)
        (fun t ↦ H.adjTensor (m + 1) (Fin.cons u t) * ∏ j : Fin m, z (t j))
        (fun t ↦ H.adjTensor (m + 1) (Fin.cons (σ u) t) * ∏ j : Fin m, y (t j))
        fun t ↦ ?_).trans hcon
      have hcons : Fin.cons (σ u) ((Equiv.piCongrRight fun _ ↦ σ) t) =
          σ ∘ Fin.cons u t := by
        ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
      rw [hcons, hadj]
      rfl
  exact congrFun (H.eq_principalEigenvec_of_isEigenvector hk hV hU hConn hz_sph hz_pos hz_eig) v

end FintypePrincipal
end PrincipalEigenpairs
end Hypergraph
end
