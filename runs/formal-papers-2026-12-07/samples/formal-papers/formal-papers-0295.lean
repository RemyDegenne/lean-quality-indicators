public section

open scoped Finset SimpleGraph

namespace Papers.arxiv_2512_00896

theorem thm_4_3_part3 {V W : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (htri : ¬ G.CliqueFree 3) [DecidableRel (cliqueEdgeSubgraph 3 G).Adj]
    (F : SimpleGraph W) (hF : ∀ w : W, ∃ w' : W, F.Adj w w')
    (h : (1 / 2 : ℝ) * ((cliqueEdgeSubgraph 3 G).maxDegree : ℝ) *
        spex (cliqueEdgeSubgraph 3 G).maxDegree F < cliqueSpectralRadius 3 G) :
    (⊤ : SimpleGraph Unit).join F ⊑ G := by
  have hρH_pos : 0 < (cliqueEdgeSubgraph 3 G).adjSpectralRadius :=
    cliqueEdgeSubgraph_three_adjSpectralRadius_pos htri
  have hρH_le : (cliqueEdgeSubgraph 3 G).adjSpectralRadius ≤
      ((cliqueEdgeSubgraph 3 G).maxDegree : ℝ) :=
    (cliqueEdgeSubgraph 3 G).adjSpectralRadius_le_maxDegree
  have hspex_nn : 0 ≤ spex (cliqueEdgeSubgraph 3 G).maxDegree F :=
    spex_nonneg (cliqueEdgeSubgraph 3 G).maxDegree F
  have h1 : (1 / 2 : ℝ) * spex (cliqueEdgeSubgraph 3 G).maxDegree F < cliqueSpectralRatio 3 G := by
    rw [cliqueSpectralRatio_eq_div, lt_div_iff₀ hρH_pos]
    calc (1 / 2 : ℝ) * spex (cliqueEdgeSubgraph 3 G).maxDegree F *
          (cliqueEdgeSubgraph 3 G).adjSpectralRadius
        = (1 / 2 : ℝ) * (cliqueEdgeSubgraph 3 G).adjSpectralRadius *
            spex (cliqueEdgeSubgraph 3 G).maxDegree F := by ring
      _ ≤ (1 / 2 : ℝ) * ((cliqueEdgeSubgraph 3 G).maxDegree : ℝ) *
            spex (cliqueEdgeSubgraph 3 G).maxDegree F :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hρH_le (by norm_num)) hspex_nn
      _ < cliqueSpectralRadius 3 G := h
  exact thm_4_3_part1 G htri F hF h1

end Papers.arxiv_2512_00896
end
