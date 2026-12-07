@[expose] public section

open PaperLib

open Filter Topology

open PaperLib.Dynamics (l1Norm)

namespace Papers.arxiv_2409_13450

section SeparatingCurve

theorem sepCurve_lt_iff {θ : Fin 2 → ℝ} (hθ : ∀ i, 0 < θ i) {t s : ℝ}
    (ht : t ∈ Set.Icc 0 (2 / θ 0)) (hs : 0 ≤ s) :
    sepCurve θ t < s ↔ 1 < quadOpGauge θ ![t, s] := by
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [← quadOpGauge_sepCurve hθ ht]
    exact quadOpGauge_twoD_strictMono hθ (pair_mem_nonnegOrthant ht.1 (sepCurve_nonneg θ t))
      (pair_mem_nonnegOrthant ht.1 hs)
      (fun i ↦ by fin_cases i <;> [exact le_rfl; exact hlt.le])
      (fun he ↦ hlt.ne (by simpa using congrFun he 1))
  · by_contra hle_not
    have hle1 : quadOpGauge θ ![t, s] ≤ 1 := by
      rw [← quadOpGauge_sepCurve hθ ht]
      exact quadOpGauge_mono (by norm_num) hθ (pair_mem_nonnegOrthant ht.1 hs)
        (pair_mem_nonnegOrthant ht.1 (sepCurve_nonneg θ t))
        (fun i ↦ by fin_cases i <;> [exact le_rfl; exact not_lt.mp hle_not])
    linarith

end SeparatingCurve
end Papers.arxiv_2409_13450
end
