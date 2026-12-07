public section

namespace Papers.arxiv_2412_01484

universe u v w u₁ u₂

section ReplRule

variable {Pred : ℕ → Type u} {Cons : Type v} {Nom : Type w}

lemma biasedInterp_replRule_rr {L R : Set (Form Pred Cons Nom)} {b₁ b₂ : ObjAtom Cons}
    {φ φ' : Form Pred Cons Nom} (hp₁ : φ ∈ R) (hp₂ : .eq b₁ b₂ ∈ R)
    (hb₁ : b₁ ∈ BranchObjAtoms (L ∪ R)) (hb₂ : b₂ ∈ BranchObjAtoms (L ∪ R))
    (hrepl : Form.IsObjRepl b₁ b₂ φ φ') {χ : Form Pred Cons Nom}
    (hχ : IsBiasedInterp.{u, v, w, u₁, u₂} L (R ∪ {φ'}) χ) :
    IsBiasedInterp.{u, v, w, u₁, u₂} L R χ :=
  biasedInterp_step_right hχ
    (branchPreds_singleton_subset hp₁ (by rw [hrepl.preds_eq]))
    (branchCons_repl_singleton hp₁ hp₂ hrepl)
    (branchFVars_repl_singleton hp₁ hp₂ hrepl)
    (branchNoms_singleton_subset hp₁ (by rw [hrepl.noms_eq]))
    (fun M t v hR _ hδ ↦ by
      rcases Set.mem_singleton_iff.mp hδ with rfl
      have heq : evalObjAtom M v b₁ = evalObjAtom M v b₂ := by
        simpa [sat_eq] using hR (.eq b₁ b₂) hp₂
      exact (sat_isObjRepl (mem_branchObjAtoms_isFreeOrCons hb₁)
        (mem_branchObjAtoms_isFreeOrCons hb₂) heq hrepl).mp (hR φ hp₁))

end ReplRule
end Papers.arxiv_2412_01484
end
