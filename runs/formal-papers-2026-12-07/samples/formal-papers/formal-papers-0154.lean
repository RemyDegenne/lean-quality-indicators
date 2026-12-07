public section

open Filter Metric PaperLib Set Topology

open scoped ZeroAtInfty

namespace Papers.arxiv_2210_13306

section MainTheorems

theorem exists_weaklyNull_net_of_isPositiveLASQ.{u} {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]
    (h : IsPositiveLASQ X) {y : X} (hy : y ∈ Metric.sphere (0 : X) 1) :
    ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I) (x : I → X),
      Tendsto (fun α ↦ toWeakSpace ℝ X (x α)) atTop (𝓝 0) ∧
      Tendsto (fun α ↦ ‖x α‖) atTop (𝓝 1) ∧
      Tendsto (fun α ↦ ‖y + x α‖) atTop (𝓝 1) ∧
      Tendsto (fun α ↦ ‖y - x α‖) atTop (𝓝 1) := by
  choose seq hseq using fun m : ℕ ↦ exists_positiveLASQ_seq_with_bounds h hy m
  let Idx : Type u := ℕ × ({ U : Set (WeakSpace ℝ X) // U ∈ 𝓝 (0 : WeakSpace ℝ X) })ᵒᵈ
  let instDir : IsDirectedOrder Idx :=
    ⟨fun a b ↦ ⟨(max a.1 b.1, OrderDual.toDual
        ⟨(OrderDual.ofDual a.2).1 ∩ (OrderDual.ofDual b.2).1,
          Filter.inter_mem (OrderDual.ofDual a.2).2 (OrderDual.ofDual b.2).2⟩),
      ⟨le_max_left a.1 b.1, Set.inter_subset_left⟩,
      ⟨le_max_right a.1 b.1, Set.inter_subset_right⟩⟩⟩
  let instNe : Nonempty Idx := ⟨(0, OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩)⟩
  have hchoice : ∀ α : Idx, ∃ j k : ℕ, j ≠ k ∧
      toWeakSpace ℝ X ((seq α.1 (j + 1)).1 - (seq α.1 (k + 1)).1) ∈
        (OrderDual.ofDual α.2).1 := fun α ↦ by
    obtain ⟨V, hVU, hV_open, h0V⟩ := mem_nhds_iff.mp (OrderDual.ofDual α.2).2
    have h0V' : toWeakSpace ℝ X 0 ∈ V := by simpa using h0V
    obtain ⟨K, g, δ, hδ, hg_sub⟩ := exists_fin_strongDual_ball_subset_weakSpace hV_open h0V'
    let T : X →L[ℝ] (Fin K → ℝ) := ContinuousLinearMap.pi g
    obtain ⟨j, k, hjk, hT_lt⟩ := exists_lt_norm_sub_lt T
      (fun n ↦ ((seq α.1 (n + 1)).2.2).le) hδ
    refine ⟨j, k, hjk.ne, hVU (@hg_sub ((seq α.1 (j + 1)).1 - (seq α.1 (k + 1)).1)
      fun r ↦ ?_)⟩
    have hcoord : g r ((seq α.1 (j + 1)).1 - (seq α.1 (k + 1)).1) - g r 0 =
        (T (seq α.1 (j + 1)).1 - T (seq α.1 (k + 1)).1) r := by
      simp [T, map_sub]
    rw [hcoord]
    exact (norm_le_pi_norm (T (seq α.1 (j + 1)).1 - T (seq α.1 (k + 1)).1) r).trans_lt hT_lt
  choose jOf kOf hjNe hkMem using hchoice
  let x : Idx → X := fun α ↦ (seq α.1 (jOf α + 1)).1 - (seq α.1 (kOf α + 1)).1
  have hweak : Tendsto (fun α ↦ toWeakSpace ℝ X (x α)) atTop (𝓝 0) := by
    rw [Filter.tendsto_atTop']
    intro U hU
    refine ⟨(0, OrderDual.toDual ⟨U, hU⟩), fun α hα ↦ hα.2 (hkMem α)⟩
  have hnorm_bnd : ∀ (φ : X → ℝ),
      (∀ α : Idx, |φ (x α) - 1| ≤ (α.1 + 1 : ℝ)⁻¹) →
      Tendsto (fun α ↦ φ (x α)) atTop (𝓝 1) := fun φ hφ ↦ by
    rw [Filter.tendsto_atTop']
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨(M, OrderDual.toDual ⟨Set.univ, Filter.univ_mem⟩), fun α hα ↦ hball ?_⟩
    have hM_le : (M : ℝ) + 1 ≤ (α.1 : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hα.1
    have hinv_le : (α.1 + 1 : ℝ)⁻¹ ≤ (M + 1 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hM_le
    rw [Metric.mem_ball, Real.dist_eq]
    exact (hφ α).trans_lt (hinv_le.trans_lt (by simpa [one_div] using hM))
  refine ⟨Idx, inferInstance, instDir, instNe, x, hweak, ?_, ?_, ?_⟩
  · exact hnorm_bnd norm fun α ↦ (hseq α.1 (jOf α) (kOf α) (hjNe α)).1
  · exact hnorm_bnd (fun z ↦ ‖y + z‖) fun α ↦ (hseq α.1 (jOf α) (kOf α) (hjNe α)).2.1
  · exact hnorm_bnd (fun z ↦ ‖y - z‖) fun α ↦ (hseq α.1 (jOf α) (kOf α) (hjNe α)).2.2

end MainTheorems
end Papers.arxiv_2210_13306
end
