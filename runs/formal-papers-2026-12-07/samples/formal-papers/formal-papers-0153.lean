public section

open Filter Set Topology

open scoped Topology

namespace Papers.arxiv_2104_13350

theorem IsUpdatingQueueSol.periodic_extrema_and_amplitude {N : ℕ} {lam μ θ Δ : ℝ}
    {q : ℝ → Fin N → ℝ} (hq : IsUpdatingQueueSol N lam μ θ Δ q) (hμ : 0 < μ) (hΔ : 0 < Δ)
    (hper : ∀ t ∈ Ici (0 : ℝ), q (t + 2 * Δ) = q t) (i : Fin N) :
    IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) (min (q 0 i) (q Δ i)) ∧
      IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) (max (q 0 i) (q Δ i)) ∧
      (sSup ((fun t ↦ q t i) '' Ici (0 : ℝ)) -
        sInf ((fun t ↦ q t i) '' Ici (0 : ℝ))) / 2 =
        (max (q 0 i) (q Δ i) - min (q 0 i) (q Δ i)) / 2 := by
  have hgrid : ∀ k : ℕ, q ((k : ℝ) * Δ) = q 0 ∨ q ((k : ℝ) * Δ) = q Δ := by
    have htwo : ∀ k : ℕ, q (((k + 2 : ℕ) : ℝ) * Δ) = q ((k : ℝ) * Δ) := fun k ↦ by
      rw [show ((k + 2 : ℕ) : ℝ) * Δ = (k : ℝ) * Δ + 2 * Δ by push_cast; ring]
      exact hper ((k : ℝ) * Δ) (mul_nonneg (Nat.cast_nonneg k) hΔ.le)
    intro k
    simpa [zero_mul, Nat.cast_one, one_mul] using
      grid_two_vals_of_step_two (fun m : ℕ ↦ q ((m : ℝ) * Δ)) htwo k
  have hbd : ∀ t ∈ Ici (0 : ℝ),
      min (q 0 i) (q Δ i) ≤ q t i ∧ q t i ≤ max (q 0 i) (q Δ i) := by
    intro t ht
    set k : ℕ := Int.toNat ⌊t / Δ⌋
    have ht_icc : t ∈ Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) :=
      Ico_subset_Icc_self (mem_Ico_natFloor hΔ ht)
    obtain ⟨hmin, hmax⟩ := hq.mem_Icc_min_max_endpoints hμ hΔ k ht_icc i
    have hk : min (q 0 i) (q Δ i) ≤ q ((k : ℝ) * Δ) i ∧
        q ((k : ℝ) * Δ) i ≤ max (q 0 i) (q Δ i) := by
      rcases hgrid k with h | h <;> rw [h]
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    have hk1 : min (q 0 i) (q Δ i) ≤ q (((k + 1 : ℕ) : ℝ) * Δ) i ∧
        q (((k + 1 : ℕ) : ℝ) * Δ) i ≤ max (q 0 i) (q Δ i) := by
      rcases hgrid (k + 1) with h | h <;> rw [h]
      · exact ⟨min_le_left _ _, le_max_left _ _⟩
      · exact ⟨min_le_right _ _, le_max_right _ _⟩
    exact ⟨(le_min hk.1 hk1.1).trans hmin, hmax.trans (max_le hk.2 hk1.2)⟩
  have hleast : IsLeast ((fun t ↦ q t i) '' Ici (0 : ℝ)) (min (q 0 i) (q Δ i)) := by
    refine ⟨?_, ?_⟩
    · rcases le_total (q 0 i) (q Δ i) with hle | hge
      · exact ⟨0, le_rfl, (min_eq_left hle).symm⟩
      · exact ⟨Δ, hΔ.le, (min_eq_right hge).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hbd t ht).1
  have hgreat : IsGreatest ((fun t ↦ q t i) '' Ici (0 : ℝ)) (max (q 0 i) (q Δ i)) := by
    refine ⟨?_, ?_⟩
    · rcases le_total (q 0 i) (q Δ i) with hle | hge
      · exact ⟨Δ, hΔ.le, (max_eq_right hle).symm⟩
      · exact ⟨0, le_rfl, (max_eq_left hge).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hbd t ht).2
  refine ⟨hleast, hgreat, ?_⟩
  rw [hgreat.csSup_eq, hleast.csInf_eq]

end Papers.arxiv_2104_13350
end
