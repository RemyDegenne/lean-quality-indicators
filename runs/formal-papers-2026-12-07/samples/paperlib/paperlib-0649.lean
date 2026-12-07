@[expose] public section

open Finset Filter

open scoped Topology

namespace ProbabilityTheory

section CostProcessesAndLittleLaw

variable {A D : ℕ → ℕ} {W : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {r G : ℝ}

theorem tendsto_discreteSystemCostRate_cesaro (hmono : Monotone A) (hA : Tendsto A atTop atTop)
    (hf_nonneg : ∀ k τ, 0 ≤ f k τ) (hW_nonneg : ∀ k, 0 ≤ W k)
    (hf_supp : ∀ (k τ : ℕ), ¬ ((A k : ℝ) < (τ : ℝ) ∧ (τ : ℝ) ≤ (A k : ℝ) + W k) → f k τ = 0)
    (hlam_nonneg : 0 ≤ r)
    (hlam : Tendsto (fun τ : ℕ ↦ (discreteEventCount A τ : ℝ) / τ) atTop (𝓝 r))
    (hG : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range n, discreteCustomerCost f k) / n) atTop (𝓝 G))
    (hwin : r = 0 ∨ Tendsto (fun k : ℕ ↦ W k / (A k : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun τ : ℕ ↦ (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / τ)
      atTop (𝓝 (r * G)) := by
  have hU_lim := tendsto_sum_arrival_div hmono hA hlam hG
  have hS_le_U : ∀ τ : ℕ, (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / (τ : ℝ) ≤
      (∑ k ∈ discreteEventSet A τ, discreteCustomerCost f k) / (τ : ℝ) := fun τ ↦
    div_le_div_of_nonneg_right
      (sum_discreteSystemCostRate_le_sum_discreteCustomerCost_arrived hA hf_nonneg hW_nonneg
        hf_supp τ) (Nat.cast_nonneg τ)
  rcases hwin with rfl | hW_zero
  · rw [zero_mul] at hU_lim ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU_lim
      (fun τ ↦ div_nonneg (Finset.sum_nonneg fun j _ ↦ discreteSystemCostRate_nonneg hf_nonneg j)
        (Nat.cast_nonneg τ)) hS_le_U
  · have hG_nonneg : 0 ≤ G := ge_of_tendsto' hG fun n ↦
      div_nonneg (Finset.sum_nonneg fun k _ ↦ discreteCustomerCost_nonneg hf_nonneg k)
        (Nat.cast_nonneg n)
    have hrG_nonneg : 0 ≤ r * G := mul_nonneg hlam_nonneg hG_nonneg
    rw [Metric.tendsto_atTop]; intro ε hε
    let δ : ℝ := ε / (2 * (r * G + 1))
    have hδ_pos : 0 < δ := by positivity
    have h1δ_pos : 0 < 1 + δ := by positivity
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((hW_zero.eventually (eventually_lt_nhds hδ_pos)).and (Filter.tendsto_atTop.mp hA 1))
    let m : ℕ → ℕ := fun τ ↦ ⌊(τ : ℝ) / (1 + δ)⌋₊
    let C : ℝ := ∑ k ∈ Finset.range N₁, discreteCustomerCost f k
    have hm_top := tendsto_floor_div_const_atTop h1δ_pos
    have hL_lim : Tendsto (fun τ : ℕ ↦ ((m τ : ℝ) / (τ : ℝ)) *
        ((∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k) / (m τ : ℝ)) -
          C / (τ : ℝ)) atTop (𝓝 ((1 + δ)⁻¹ * (r * G) - 0)) :=
      ((tendsto_floor_div_const_ratio h1δ_pos).mul (hU_lim.comp hm_top)).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hL_lim
    have hgap : r * G - ε / 2 < (1 + δ)⁻¹ * (r * G) := by
      have hdiff : r * G - (1 + δ)⁻¹ * (r * G) = δ * (r * G) / (1 + δ) := by
        field_simp [h1δ_pos.ne']; ring
      have hδ_eval : δ * (r * G + 1) = ε / 2 := by
        dsimp [δ]; field_simp [show r * G + 1 ≠ 0 by positivity]
      linarith [div_le_self (show 0 ≤ δ * (r * G) by positivity) (by linarith : 1 ≤ 1 + δ),
        mul_lt_mul_of_pos_left (by linarith : r * G < r * G + 1) hδ_pos]
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((hL_lim.eventually (eventually_gt_nhds hgap)).and
        ((hU_lim.eventually (eventually_lt_nhds (by linarith : r * G < r * G + ε / 2))).and
          ((Filter.tendsto_atTop.mp hm_top 1).and (eventually_ge_atTop (1 : ℕ)))))
    refine ⟨M, fun τ hτ ↦ ?_⟩; obtain ⟨hlow_τ, hhigh_τ, hm1_τ, hτ1⟩ := hM τ hτ
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.mpr hτ1
    have hm_le_τ : m τ ≤ τ := by
      exact_mod_cast (Nat.floor_le (a := (τ : ℝ) / (1 + δ)) (by positivity)).trans
        (div_le_self hτ_pos.le (by linarith))
    have hsub_union : discreteEventSet A (m τ) ⊆
        Finset.range N₁ ∪ {n ∈ discreteEventSet A τ | (A n : ℝ) + W n ≤ (τ : ℝ)} := fun k hk ↦ by
      by_cases hkN : k < N₁
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr hkN)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨monotone_discreteEventSet A hm_le_τ hk, ?_⟩)
        obtain ⟨hWk, hAk1⟩ := hN₁ k (Nat.le_of_not_lt hkN)
        have hW_le := le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hAk1)).mp hWk)
        have hAk_div : (A k : ℝ) ≤ (τ : ℝ) / (1 + δ) :=
          (Nat.cast_le.mpr ((mem_discreteEventSet_iff hA).mp hk)).trans
            (Nat.floor_le (by positivity))
        have hprod := mul_le_mul_of_nonneg_left hAk_div h1δ_pos.le
        rw [mul_div_cancel₀ _ h1δ_pos.ne'] at hprod; linarith
    have hsum_m_le : ∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k ≤
        C + ∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_union
        fun k _ _ ↦ discreteCustomerCost_nonneg hf_nonneg k
      have h2 := Finset.sum_union_inter (s₁ := Finset.range N₁)
        (s₂ := {n ∈ discreteEventSet A τ | (A n : ℝ) + W n ≤ (τ : ℝ)}) (f := discreteCustomerCost f)
      have h2_nn : 0 ≤ ∑ k ∈ Finset.range N₁ ∩
          {n ∈ discreteEventSet A τ | (A n : ℝ) + W n ≤ (τ : ℝ)}, discreteCustomerCost f k :=
        Finset.sum_nonneg fun k _ ↦ discreteCustomerCost_nonneg hf_nonneg k
      linarith [sum_discreteCustomerCost_completed_le_sum_discreteSystemCostRate
        hA hf_nonneg hW_nonneg hf_supp τ]
    have hm_ne : (m τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm1_τ)
    have hτ_ne : (τ : ℝ) ≠ 0 := hτ_pos.ne'
    have hL_le_S : ((m τ : ℝ) / (τ : ℝ)) *
          ((∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k) / (m τ : ℝ)) - C / (τ : ℝ) ≤
        (∑ j ∈ Finset.Icc 1 τ, discreteSystemCostRate f j) / (τ : ℝ) := by
      rw [show ((m τ : ℝ) / (τ : ℝ)) *
          ((∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k) / (m τ : ℝ)) =
          (∑ k ∈ discreteEventSet A (m τ), discreteCustomerCost f k) / (τ : ℝ) by field_simp,
        ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hτ_pos.le
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hlow_τ.trans_le hL_le_S], by linarith [(hS_le_U τ).trans_lt hhigh_τ]⟩

end CostProcessesAndLittleLaw
end ProbabilityTheory
end
