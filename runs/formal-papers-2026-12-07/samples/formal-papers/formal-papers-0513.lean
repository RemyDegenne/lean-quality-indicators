public section

namespace Papers.arxiv_2209_09802

open Filter Function Matrix Metric Set Topology

section StabilityCones

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem convex_admissibleCommunities_and_invasionRate
    {A : Matrix ι ι ℝ} (hA : A.IsVolterraLyapunovStable) {b₁ b₂ : ι → ℝ}
    (hE : admissibleCommunities A b₁ = admissibleCommunities A b₂)
    (hr₁ : ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I, invasionRate A b₁ I i ≠ 0)
    (hr₂ : ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I, invasionRate A b₂ I i ≠ 0)
    (hsgn : ∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I,
      (0 < invasionRate A b₁ I i ↔ 0 < invasionRate A b₂ I i))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let b_t := t • b₁ + (1 - t) • b₂
    admissibleCommunities A b_t = admissibleCommunities A b₁ ∧
    (∀ I i, invasionRate A b_t I i = t * invasionRate A b₁ I i + (1 - t) * invasionRate A b₂ I i) ∧
    (∀ I ∈ admissibleCommunities A b₁, ∀ i ∉ I, invasionRate A b_t I i ≠ 0 ∧
      (0 < invasionRate A b₁ I i ↔ 0 < invasionRate A b_t I i)) := by
  intro b_t; have ht0 : 0 ≤ t := ht.1; have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hlin : ∀ I i,
      invasionRate A b_t I i = t * invasionRate A b₁ I i + (1 - t) * invasionRate A b₂ I i :=
    fun I i ↦ invasionRate_linear_comb A I i t (1 - t) b₁ b₂
  have hconv_pos : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < t * x + (1 - t) * y := fun hx hy ↦
    (eq_or_lt_of_le ht0).elim (fun h ↦ by subst h; simpa using hy)
      (fun htp ↦ add_pos_of_pos_of_nonneg (mul_pos htp hx) (mul_nonneg ht1 hy.le))
  have hconv_neg : ∀ {x y : ℝ}, x < 0 → y < 0 → t * x + (1 - t) * y < 0 := fun hx hy ↦ by
    linarith [hconv_pos (neg_pos.mpr hx) (neg_pos.mpr hy)]
  have hadm_eq : admissibleCommunities A b_t = admissibleCommunities A b₁ := by
    ext I; constructor
    · intro hI_bt; by_contra hI_not
      let J₁ : Finset ι := subcommunityGASSCommunity A b₁ hA I
      have hJ₁_sub : J₁ ⊆ I := subcommunityGASSCommunity_subset b₁ hA I
      have hJ₁_adm₁ := subcommunityGASSCommunity_mem_admissibleCommunities b₁ hA I
      obtain ⟨i₀, hi₀_I, hi₀_not⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨hJ₁_sub, fun heq ↦ hI_not (heq ▸ hJ₁_adm₁)⟩)
      let w_t : I → ℝ := subvector (equilibriumOfCommunity A b_t J₁) I
      have hext_wt : extendByZero I w_t = equilibriumOfCommunity A b_t J₁ := by
        ext k; by_cases hk : k ∈ I
        · simp [w_t, hk]
        · simp [w_t, hk, equilibriumOfCommunity_eq_zero_of_notMem A b_t fun h ↦ hk (hJ₁_sub h)]
      have hAI := appendixC_vlStable_principalSubmatrix hA I
      have hlcp_wt : Complementarity.IsLCPSolution (-(principalSubmatrix A I))
          (-(subvector b_t I)) w_t := by
        rw [Complementarity.isLCPSolution_iff]
        have hnn₁ :=
          equilibriumOfCommunity_mem_nonnegCone hA (mem_admissibleCommunities_iff.mp hJ₁_adm₁)
        have hnn₂ := equilibriumOfCommunity_mem_nonnegCone hA
          (mem_admissibleCommunities_iff.mp (hE ▸ hJ₁_adm₁))
        have hres_eq : ∀ k : I, (-(principalSubmatrix A I) *ᵥ w_t + -(subvector b_t I)) k =
            -(invasionRate A b_t J₁ k.1) := fun k ↦ by
          simp only [Pi.add_apply, Pi.neg_apply, Matrix.neg_mulVec, subvector_apply]
          rw [← mulVec_extendByZero_of_mem A I w_t k.2, hext_wt, invasionRate_def]; ring
        refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
        · change 0 ≤ equilibriumOfCommunity A b_t J₁ k.1
          rw [equilibriumOfCommunity_linear_comb A J₁ t (1 - t) b₁ b₂]
          exact add_nonneg (mul_nonneg ht0 (hnn₁ k.1)) (mul_nonneg ht1 (hnn₂ k.1))
        · rw [hres_eq k]; by_cases hkJ₁ : k.1 ∈ J₁
          · rw [invasionRate_eq_zero_of_mem hA b_t hkJ₁, neg_zero]
          · have hr₁_lt := lt_of_le_of_ne (invasionRate_subcommunityGASSCommunity_nonpos b₁ hA k.2)
              (hr₁ J₁ hJ₁_adm₁ k.1 hkJ₁)
            have hr₂_lt := lt_of_le_of_ne (not_lt.mp fun hp ↦ not_lt_of_gt hr₁_lt
              ((hsgn J₁ hJ₁_adm₁ k.1 hkJ₁).mpr hp)) (hr₂ J₁ hJ₁_adm₁ k.1 hkJ₁)
            rw [hlin J₁ k.1]; linarith [hconv_neg hr₁_lt hr₂_lt]
        · rw [hres_eq k]; by_cases hkJ₁ : k.1 ∈ J₁
          · rw [invasionRate_eq_zero_of_mem hA b_t hkJ₁, neg_zero, mul_zero]
          · rw [show w_t k = 0 from equilibriumOfCommunity_eq_zero_of_notMem A b_t hkJ₁, zero_mul]
      let v_t : I → ℝ := -((principalSubmatrix A I)⁻¹ *ᵥ subvector b_t I)
      have hvt_pos :=
        (isAdmissibleCommunity_iff_inv_neg_pos hA b_t I).mp (mem_admissibleCommunities_iff.mp hI_bt)
      have hvt_sys : principalSubmatrix A I *ᵥ v_t = -subvector b_t I := by
        dsimp [v_t]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hAI.det_ne_zero), Matrix.one_mulVec]
      have hwt_eq_vt : w_t = v_t := (gassOf_unique_lcp hAI (subvector b_t I) hlcp_wt).trans
        (gassOf_eq_of_pos_solve hAI (subvector b_t I) (fun k ↦ (hvt_pos k).le) hvt_sys)
      have hpos_i₀ : 0 < v_t ⟨i₀, hi₀_I⟩ := hvt_pos ⟨i₀, hi₀_I⟩
      rw [← hwt_eq_vt, show w_t ⟨i₀, hi₀_I⟩ = 0 from
        equilibriumOfCommunity_eq_zero_of_notMem A b_t hi₀_not] at hpos_i₀
      exact lt_irrefl 0 hpos_i₀
    · intro hI₁; have hI₂ : I ∈ admissibleCommunities A b₂ := hE ▸ hI₁
      rw [mem_admissibleCommunities_iff, isAdmissibleCommunity_iff_inv_neg_pos hA b_t I]; intro k
      rw [← equilibriumOfCommunity_apply_of_mem A b_t k.2,
        equilibriumOfCommunity_linear_comb A I t (1 - t) b₁ b₂]
      exact hconv_pos
        (equilibriumOfCommunity_pos_of_mem hA (mem_admissibleCommunities_iff.mp hI₁) k.2)
        (equilibriumOfCommunity_pos_of_mem hA (mem_admissibleCommunities_iff.mp hI₂) k.2)
  refine ⟨hadm_eq, hlin, fun I hI i hi ↦ ?_⟩; rw [hlin I i]
  rcases lt_or_gt_of_ne (hr₁ I hI i hi) with hlt₁ | hgt₁
  · have hlt_t := hconv_neg hlt₁ (lt_of_le_of_ne (not_lt.mp fun hp₂ ↦ not_lt_of_gt hlt₁
      ((hsgn I hI i hi).mpr hp₂)) (hr₂ I hI i hi))
    exact ⟨hlt_t.ne, iff_of_false (not_lt_of_gt hlt₁) (not_lt_of_gt hlt_t)⟩
  · have hgt_t := hconv_pos hgt₁ ((hsgn I hI i hi).mp hgt₁)
    exact ⟨hgt_t.ne', iff_of_true hgt₁ hgt_t⟩

end StabilityCones
end Papers.arxiv_2209_09802
end
