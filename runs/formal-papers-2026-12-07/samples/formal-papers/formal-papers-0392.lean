public section

namespace Papers.arxiv_2105_07531

namespace CtxNoRingQ

theorem by_contra {R : Type*} {Ax : Formula R → Prop} (hAx : ∀ χ, Ax χ → χ.IsLC)
    {Γ : List (Formula R)} {φ : Formula R}
    (h : CtxNoRingQ Ax (φ.not :: Γ) (.falsum R)) : CtxNoRingQ Ax Γ φ := by
  have hφ : φ.IsLC := h.1 φ.not List.mem_cons_self
  have hΓ : ∀ ψ ∈ Γ, ψ.IsLC := (imp_intro h).1
  have hlem : CtxNoRingQ Ax Γ (φ.not.or φ) := ofFOL hAx hΓ (.lem hφ)
  have hleft : CtxNoRingQ Ax (φ.not :: Γ) φ :=
    exfalso hAx (ofFOL hAx h.1 (.eqInd_refl IndTerm.zero_isLC)) h hφ
  have hright : CtxNoRingQ Ax (φ :: Γ) φ :=
    hyp (List.forall_mem_cons.mpr ⟨hφ, hΓ⟩) List.mem_cons_self
  exact or_elim hAx hlem hleft hright

end CtxNoRingQ
end Papers.arxiv_2105_07531
end
