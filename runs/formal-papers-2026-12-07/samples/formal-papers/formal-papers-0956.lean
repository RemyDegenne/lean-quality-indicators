public section

namespace Papers.arxiv_2607_23155

open SimpleGraph

section MainCaterpillarTheorem

variable {V : Type*}

theorem rho_caterpillarHalin_le_four_thirds : rho CaterpillarHalinFamily ≤ 4 / 3 := by
  refine rho_le_of_forall_ratio_le (by norm_num) ?_
  intro q hq _
  induction q using Quotient.ind with
  | _ G =>
    have hcat : IsCaterpillarHalin G.2 := (mem_caterpillarHalinFamily_mk G).mp hq
    rw [UnlabeledGraph.evc_mk, UnlabeledGraph.mvc_mk]
    have h34 : 3 * evcNat G.2 ≤ 4 * mvc G.2 := caterpillarHalin_evc_le_four_thirds_mvc hcat
    rcases isCaterpillarHalin_iff.mp hcat with ⟨H, hHG, _⟩
    have hpos : (0 : ℝ) < (mvc G.2 : ℝ) := by
      rw [← hHG]; have := H.two_le_mvc; positivity
    rw [div_le_iff₀ hpos]
    have hcast : (3 : ℝ) * (evcNat G.2 : ℝ) ≤ (4 : ℝ) * (mvc G.2 : ℝ) := by exact_mod_cast h34
    linarith

end MainCaterpillarTheorem
end Papers.arxiv_2607_23155
end
