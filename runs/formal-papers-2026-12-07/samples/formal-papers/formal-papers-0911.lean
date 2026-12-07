@[expose] public section

noncomputable section

open Filter Function Metric Set Topology

open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2104_00338

section NLDGLGlobal

theorem nldglSemigroup_eq_of_isGlobalForwardODESol (α β δ : ℝ) (g v₀ : lp (fun _ : ℤ ↦ ℂ) 2)
    {v : ℝ → lp (fun _ : ℤ ↦ ℂ) 2}
    (hv : ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ v)
    {t : ℝ} (ht : 0 ≤ t) :
    nldglSemigroup α β δ g t v₀ = v t := by
  rw [nldglSemigroup_def]
  by_cases h1 : 0 ≤ t
  · have h2 : ∃ w : ℝ → lp (fun _ : ℤ ↦ ℂ) 2,
        ODE.IsGlobalForwardODESol (nldglOp α β δ g) Set.univ v₀ w := ⟨v, hv⟩
    simp only [h1, h2, ↓reduceDIte]
    exact eqOn_Ici_of_isGlobalForwardODESol_salernoOp α β 0 1 δ g v₀
      (by simpa only [nldglOp_def] using h2.choose_spec)
      (by simpa only [nldglOp_def] using hv) ht
  · exact False.elim (h1 ht)

end NLDGLGlobal
end Papers.arxiv_2104_00338
end
end
