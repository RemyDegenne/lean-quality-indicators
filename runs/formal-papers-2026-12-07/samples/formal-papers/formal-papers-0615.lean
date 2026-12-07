public section

open Filter MeasureTheory Set

open scoped ContDiff Topology

namespace Papers.arxiv_2208_05685

section FirstOrderConvergence

theorem thm3_converges_of_strictBound (prob : BVPProblem) {M_b M : ℝ} {L : Fin 8 → ℝ}
    {ψ₀ : ℝ → ℝ} (hM_b : 0 ≤ M_b) (hM_lt : M_b < M)
    (hφ_cd : ∀ m, ContDiffOn ℝ 2 (prob.φ m) (Icc 0 1))
    (hφ_mem : ∀ m, ∀ t ∈ Icc 0 1, prob.φ m t ∈ Icc 0 1)
    (hf_cd : ContDiffOn ℝ 2 (Function.uncurry prob.f) (prob.domainD M))
    (hf_bd : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M_b)
    (hL_nn : ∀ i, 0 ≤ L i)
    (hf_lip : ∀ (t : ℝ) (x₁ x₂ : Fin 8 → ℝ),
      (t, x₁) ∈ prob.domainD M → (t, x₂) ∈ prob.domainD M →
      |prob.f t x₁ - prob.f t x₂| ≤ ∑ i : Fin 8, L i * |x₁ i - x₂ i|)
    (hq : contractionConst L < 1)
    (hψ₀_cd : ContDiffOn ℝ 2 ψ₀ (Icc 0 1))
    (hψ₀_bd : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M_b) :
    let u := prob.exactSolU (hM_b.trans_lt hM_lt).le (fun m ↦ (hφ_cd m).continuousOn) hφ_mem
      hf_cd.continuousOn (fun p hp ↦ (hf_bd p hp).trans hM_lt.le) hL_nn hf_lip hq
    let d := supNormIcc (fun s ↦ iterPsi prob ψ₀ 1 s - ψ₀ s)
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧ ∀ {N : ℕ}, N₀ ≤ N → ∀ k : ℕ,
      let p_k := iterErrorFactor (contractionConst L) k
      discSupNorm N (fun t ↦ discU prob ψ₀ N k t - u t) ≤
          greenL1Bound 0 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discY prob ψ₀ N k t - derivWithin u (Icc 0 1) t) ≤
          greenL1Bound 1 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discV prob ψ₀ N k t - iteratedDerivWithin 2 u (Icc 0 1) t) ≤
          greenL1Bound 2 * (p_k * d) + C / (N : ℝ) ∧
        discSupNorm N (fun t ↦ discZ prob ψ₀ N k t - iteratedDerivWithin 3 u (Icc 0 1) t) ≤
          greenL1Bound 3 * (p_k * d) + C / (N : ℝ) := by
  intro u d
  obtain ⟨N₀, C, hN₀, hC, hprop4⟩ := prop4_converges_of_strictBound prob hM_b hM_lt hφ_cd hφ_mem
    hf_cd hf_bd hL_nn hf_lip hq hψ₀_cd hψ₀_bd
  have hM_le : 0 ≤ M := (hM_b.trans_lt hM_lt).le
  have hφ_cont : ∀ m, ContinuousOn (prob.φ m) (Icc 0 1) := fun m ↦ (hφ_cd m).continuousOn
  have hf_bd' : ∀ p ∈ prob.domainD M, |prob.f p.1 p.2| ≤ M := fun p hp ↦ (hf_bd p hp).trans hM_lt.le
  have hψ₀_bd' : ∀ t ∈ Icc 0 1, |ψ₀ t| ≤ M := fun t ht ↦ (hψ₀_bd t ht).trans hM_lt.le
  refine ⟨N₀, C, hN₀, hC, fun {N} hN k ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hN₀ hN
  obtain ⟨_, hU, hY, hV, hZ⟩ := hprop4 hN k
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hU
    have h2 := abs_iterU_sub_exactSolU_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
      hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterU prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hY
    have h2 := abs_iterY_sub_deriv_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn hf_bd'
      hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterY prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hV
    have h2 := abs_iterV_sub_iteratedDeriv_two_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn
      hf_bd' hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterV prob ψ₀ k (gridNode N i)) _).trans (by linarith)
  · rw [discSupNorm_le_iff]; intro i hi
    have ht := gridNode_mem_Icc hN_pos hi
    have h1 := (abs_le_discSupNorm hi _).trans hZ
    have h2 := abs_iterZ_sub_iteratedDeriv_three_le prob hM_le hφ_cont hφ_mem hf_cd.continuousOn
      hf_bd' hL_nn hf_lip hq hψ₀_cd.continuousOn hψ₀_bd' k ht
    exact (abs_sub_le _ (iterZ prob ψ₀ k (gridNode N i)) _).trans (by linarith)

end FirstOrderConvergence
end Papers.arxiv_2208_05685
end
