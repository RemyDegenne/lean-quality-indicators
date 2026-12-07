public section

namespace Combinatorics

theorem mem_ipDualFamily_multiple_poly_recurrence {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] {d k : ℕ} (T : Fin d → (X ≃ₜ X)) (hcomm : ∀ i j, Commute (T i) (T j))
    (p : Fin k → Fin d → Polynomial ℚ) (hp_int : ∀ i j, IsIntegralPoly (p i j))
    (hp_zero : ∀ i j, (p i j).eval 0 = 0) {ε : ℝ} (hε : 0 < ε) (seq : ℕ → ℤ) :
    {n : ℤ | ∃ x : X, ∀ i : Fin k,
      dist ((List.ofFn (fun j : Fin d ↦ T j ^ integralPolyEval (p i j) n)).prod x) x < ε} ∈
      ipDualFamily seq := by
  classical
  rw [mem_ipDualFamily_iff]
  intro R
  obtain ⟨sSet, hs_fin, hs_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_univ (X := X)).totallyBounded (ε / 2) (half_pos hε)
  let s : Finset X := hs_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨y₀⟩ := ‹Nonempty X›
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ y₀))
    exact ⟨z, hs_fin.mem_toFinset.mpr hz⟩
  let z₀ : s := ⟨hs_ne.choose, hs_ne.choose_spec⟩
  let colX : X → s := fun y ↦
    if h : ∃ z ∈ s, dist y z < ε / 2 then ⟨h.choose, h.choose_spec.1⟩ else z₀
  have hcolX_dist : ∀ y : X, dist y (colX y).1 < ε / 2 := by
    intro y
    have hex : ∃ z ∈ s, dist y z < ε / 2 := by
      obtain ⟨z, hz, hy⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ y))
      exact ⟨z, hs_fin.mem_toFinset.mpr hz, by simpa [Metric.mem_ball] using hy⟩
    simp only [colX, hex, ↓reduceDIte]
    exact hex.choose_spec.2
  obtain ⟨D, q, hD_pos, hq_zero, hq_eval⟩ := exists_denom_clear_poly p hp_int hp_zero
  let F : Finset (Fin d → Polynomial ℤ) := Finset.univ.image (fun i : Fin k ↦ q i)
  have hF : ∀ g ∈ F, ∀ j, (g j).eval 0 = 0 := fun g hg j ↦ by
    rcases Finset.mem_image.mp hg with ⟨i, -, rfl⟩; exact hq_zero i j
  let v : ℕ → ℤ := fun r ↦ ipSeqSum seq (R.seq r)
  let x₀ : X := Classical.arbitrary X
  let act : (Fin d → ℤ) → (X ≃ₜ X) := fun w ↦ (List.ofFn (fun j : Fin d ↦ T j ^ w j)).prod
  let c : (Fin d → ℤ) → s := fun u ↦ colX (act (fun j ↦ u j / (D : ℤ)) x₀)
  obtain ⟨u, W, col, hW_ne, hcu, hcp⟩ := exists_mono_poly_subsetSum F hF v c
  let α : Finset ℕ := W.biUnion R.seq
  have hv_sum : ∑ r ∈ W, v r = ipSeqSum seq α := by
    simp only [v, ipSeqSum, α]
    exact (Finset.sum_biUnion
      (fun i _ j _ hij ↦ ipRing_pairwiseDisjoint R trivial trivial hij)).symm
  let x : X := act (fun j ↦ u j / (D : ℤ)) x₀
  refine ⟨α, ⟨W, hW_ne, rfl⟩, x, fun i ↦ ?_⟩
  let m : Fin d → ℤ := fun j ↦ integralPolyEval (p i j) (ipSeqSum seq α)
  have hmemF : q i ∈ F := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hshift : (fun j ↦ (u j + (q i j).eval (∑ r ∈ W, v r)) / (D : ℤ)) =
      (fun j ↦ u j / (D : ℤ) + m j) := by
    funext j; rw [hv_sum, hq_eval i j (ipSeqSum seq α), mul_comm]
    exact Int.add_mul_ediv_right (u j) (m j) (by omega)
  have hcol_eq : colX (act m x) = colX x := by
    have hact : act m x = act (fun j ↦ u j / (D : ℤ) + m j) x₀ := by
      have hcomm_vec : (fun j ↦ m j + u j / (D : ℤ)) = (fun j ↦ u j / (D : ℤ) + m j) := by
        funext j; ring
      calc act m x = (act m * act (fun j ↦ u j / (D : ℤ))) x₀ := rfl
        _ = act (fun j ↦ m j + u j / (D : ℤ)) x₀ := by rw [← homeomorph_list_prod_add T hcomm]
        _ = act (fun j ↦ u j / (D : ℤ) + m j) x₀ := by rw [hcomm_vec]
    have hc_step := hcp (q i) hmemF
    simp only [c, hshift] at hc_step
    rw [hact]
    exact hc_step.trans hcu.symm
  calc dist (act m x) x
      ≤ dist (act m x) (colX (act m x)).1 + dist x (colX (act m x)).1 := dist_triangle_right _ _ _
    _ = dist (act m x) (colX (act m x)).1 + dist x (colX x).1 := by rw [hcol_eq]
    _ < ε / 2 + ε / 2 := add_lt_add (hcolX_dist (act m x)) (hcolX_dist x)
    _ = ε := add_halves ε

end Combinatorics
end
