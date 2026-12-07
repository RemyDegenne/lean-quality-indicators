namespace Papers.arxiv_2504_04308

public section

noncomputable section

open Matrix MeasureTheory

open scoped BigOperators MatrixOrder

theorem glaScalarOptRisk_def {K n d p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (S : MultitaskSpace n d Ω) (taskLen : Fin K → ℕ) (hn : ∑ k, taskLen k = n)
    (c₀ : Fin p → ℝ) (cDelim : Fin K → Fin p → ℝ) (ϕ : ℝ → ℝ) :
    glaScalarOptRisk S taskLen hn c₀ cDelim ϕ =
      sInf (Set.range fun q : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × (Fin p → ℝ) ↦
        glaScalarRisk S taskLen hn c₀ cDelim ϕ q.1 q.2.1 q.2.2) := by rfl

end
end
end Papers.arxiv_2504_04308
