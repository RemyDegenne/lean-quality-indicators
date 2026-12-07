@[expose] public section

open Matrix Polynomial

open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2512_24812

noncomputable section

local notation "α" => restitutionAlpha

local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

theorem not_exists_isLocallyStableWordPoint_pat1322 {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ u, IsLocallyStableWordPoint r pat1322Word u := by
  rintro ⟨u₀, hstab⟩; rw [pat1322Word_eq_append] at hstab
  obtain ⟨hcone0, _, lam₀, p, q, hlam₀, heig₀, hcp₀, hdom₀⟩ :=
    hstab.palindromic_neg_dominant_eig hr.1 (by simp [pat1322HalfWord])
  rw [← redMat1322J_def] at heig₀ hcp₀
  have hr_win := interval_of_dom_neg_eig hr hlam₀ hcp₀ hdom₀
  have hroot₀ : (cubic1322J r).toPoly.eval lam₀ = 0 := by rw [← charpoly_redMat1322J, hcp₀]; simp
  rw [eq_realEig1322J_of_neg hr hlam₀ hroot₀] at heig₀
  set c := ⟪rawVec1322J r, u₀⟫ / ‖rawVec1322J r‖ ^ 2
  have hsmul : u₀ = c • rawVec1322J r := eig_redMat1322J_eq_smul hr_win.1.le hr_win.2.le heig₀
  have hid : u₀ 2 * (α r * u₀ 1 - u₀ 0) = c ^ 2 * quadInvariant1322J r := by
    rw [hsmul, quadInvariant1322J_def]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  nlinarith [mul_neg_of_neg_of_pos (branchCone_subset_openQuadrantCone r _ hcone0).2
    ((mem_branchCone_one_iff r u₀).mp (by simpa [pat1322HalfWord] using hcone0)).2.2.2,
    sq_nonneg c, quadInvariant1322J_nonneg_on_Icc hr_win.1.le hr_win.2.le]

end
end Papers.arxiv_2512_24812
end
