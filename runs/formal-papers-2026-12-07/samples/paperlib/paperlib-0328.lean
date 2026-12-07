@[expose] public section

open Filter Set Topology

namespace Automorphic.EdgeLineNonvanishing

theorem not_hasAtMostSimplePoleAtOne_riemannZeta_sq {σ₀ : ℝ} (hσ₀ : σ₀ < 1) :
    ¬ HasAtMostSimplePoleAtOne σ₀ (fun s : ℂ ↦ riemannZeta s ^ 2) := by
  intro hsq
  rcases hsq.exists_bdd_norm_sub_one_mul hσ₀ with ⟨δ, hδ, B, _, hB⟩
  have hlim1 := tendsto_norm_sub_one_mul_riemannZeta_nhdsGT.pow 2
  rw [one_pow] at hlim1
  have hdiv := Filter.Tendsto.pos_mul_atTop zero_lt_one hlim1 tendsto_inv_sub_one_nhdsGT_atTop
  have hev_gt := hdiv.eventually_ge_atTop (B + 1)
  have hev_le : ∀ᶠ σ : ℝ in 𝓝[>] (1 : ℝ),
      ‖((σ : ℂ) - 1) * riemannZeta σ‖ ^ 2 * (σ - 1)⁻¹ ≤ B := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right 1 hδ)] with σ hσ
    rcases hσ with ⟨h1, hσδ⟩
    have hpos : 0 < σ - 1 := sub_pos.mpr h1
    have heq_norm : ‖((σ : ℂ) - 1) * riemannZeta σ‖ ^ 2 * (σ - 1)⁻¹ =
        ‖((σ : ℂ) - 1) * (riemannZeta σ ^ 2)‖ := by
      rw [norm_mul, norm_mul, norm_pow, norm_ofReal_sub_one_of_gt h1, mul_pow]
      calc
        (σ - 1) ^ 2 * ‖riemannZeta σ‖ ^ 2 * (σ - 1)⁻¹
          = ((σ - 1) * (σ - 1)⁻¹) * ((σ - 1) * ‖riemannZeta σ‖ ^ 2) := by ring
        _ = (σ - 1) * ‖riemannZeta σ‖ ^ 2 := by rw [mul_inv_cancel₀ hpos.ne', one_mul]
    rw [heq_norm]
    exact hB σ h1 hσδ
  rcases (hev_gt.and hev_le).exists with ⟨σ, hge, hle⟩
  linarith

end Automorphic.EdgeLineNonvanishing
end
