public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2304_02305

theorem lemma_convconc_part1 {Ci Cg Di Dg : ℝ}
    (hCg : Cg < 0) (hDg : 0 < Dg) (_hDi : 4 * Dg < Di) :
    (∃ u₀ ∈ Ioo 0 1,
      ConvexOn ℝ (Icc 0 u₀) (modelF Ci Cg Di Dg) ∧
      ConcaveOn ℝ (Icc u₀ 1) (modelF Ci Cg Di Dg)) ↔
    3 / 2 < modelS Ci Cg * modelRatioD Di Dg := by
  have habs : 0 < |Cg| * Dg := mul_pos (abs_pos.mpr hCg.ne) hDg
  have hp_eq := modelP_eq_of_s_d (Ci := Ci) (Di := Di) hCg hDg
  have hq_eq := modelQ_eq_neg_abs hCg (Dg := Dg)
  constructor
  · rintro ⟨u₀, hu0, hconv, hconc⟩
    obtain ⟨hp, rfl, _, _⟩ := modelF_convex_concave_unique_inflection hCg hDg hu0 hconv hconc
    have hinf_pos : 0 < modelInflectionPoint Ci Cg Di Dg := hu0.1
    rw [modelInflectionPoint_def] at hinf_pos
    have hsum : 0 < 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by
      have hmul := mul_pos hinf_pos (by linarith : 0 < 3 * modelP Ci Cg Di Dg)
      have heq : (2 / 3 + modelQ Cg Dg / (3 * modelP Ci Cg Di Dg)) *
          (3 * modelP Ci Cg Di Dg) = 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by
        field_simp [hp.ne']
      linarith
    rw [hp_eq, hq_eq] at hsum; nlinarith
  · intro hsd
    have hp : 0 < modelP Ci Cg Di Dg := by rw [hp_eq]; nlinarith
    have hq : modelQ Cg Dg < 0 := by rw [hq_eq]; linarith
    have h2pq : 0 < 2 * modelP Ci Cg Di Dg + modelQ Cg Dg := by rw [hp_eq, hq_eq]; nlinarith
    have h3p : 0 < 3 * modelP Ci Cg Di Dg := by linarith
    set u₀ : ℝ := modelInflectionPoint Ci Cg Di Dg
    have hu0 : u₀ ∈ Ioo 0 1 := by
      refine ⟨?_, ?_⟩
      · dsimp only [u₀]; rw [modelInflectionPoint_def]
        have hsum : 2 / 3 + modelQ Cg Dg / (3 * modelP Ci Cg Di Dg) =
            (2 * modelP Ci Cg Di Dg + modelQ Cg Dg) / (3 * modelP Ci Cg Di Dg) := by
          field_simp [hp.ne']
        rw [hsum]; exact div_pos h2pq h3p
      · dsimp only [u₀]; rw [modelInflectionPoint_def]
        linarith [div_neg_of_neg_of_pos hq h3p]
    have hroot : -3 * modelP Ci Cg Di Dg * u₀ + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg = 0 := by
      dsimp only [u₀]; rw [modelInflectionPoint_def]; field_simp [hp.ne']; ring
    refine ⟨u₀, hu0, convexOn_Icc_iff_affine_nonneg.mpr fun u hu ↦ ?_,
        concaveOn_Icc_iff_affine_nonpos.mpr fun u hu ↦ ?_⟩
    · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
          3 * modelP Ci Cg Di Dg * (u₀ - u) := by linarith
      rw [hdiff]; nlinarith [hu.2]
    · have hdiff : -3 * modelP Ci Cg Di Dg * u + 2 * modelP Ci Cg Di Dg + modelQ Cg Dg =
          -(3 * modelP Ci Cg Di Dg * (u - u₀)) := by linarith
      rw [hdiff]; nlinarith [hu.1]

end Papers.arxiv_2304_02305
end
end
