@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set

open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_09989

section Asymptotics

theorem AsympEq.mono_filter {f g : ℝ × ℝ → ℝ} {F₁ F₂ : Filter (ℝ × ℝ)}
    (hF : F₁ ≤ F₂) (h : AsympEq f g F₂) : AsympEq f g F₁ :=
  h.mono_left hF

end Asymptotics
end Papers.arxiv_2111_09989
end
