@[expose] public section

noncomputable section

open Filter Set Topology

open scoped ENNReal

namespace Papers.arxiv_2509_12257

theorem continuousOn_rho_line {b : ℝ → ℝ} {a γ yBar : ℝ}
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (fun x ↦ rho b a γ (x, yBar)) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 - γ * (1 + a * yBar) / (x * b x)) (Ioo 0 1) :=
    continuousOn_const.sub (continuousOn_const.div
      (continuousOn_id.mul (hb_cont.mono Ioo_subset_Icc_self))
      fun x hx ↦ (mul_pos hx.1 (hb_pos x (Ioo_subset_Icc_self hx))).ne')
  exact hcont.congr fun x _ ↦ rho_eq b a γ (x, yBar)

end Papers.arxiv_2509_12257
end
end
