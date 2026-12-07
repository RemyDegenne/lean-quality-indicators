public section

open scoped Matrix

namespace PaperLib.UnitCommitment

section DifferenceRepresentation

variable {T : ℕ}

theorem ofDiffCoord_mem_minUpDownPolytope_iff {mUp mDown : ℕ}
    (hmUp : 1 ≤ mUp) (hmDown : 1 ≤ mDown) {q : ({t : Fin T // 0 < t.val} ⊕ Fin T) → ℝ} :
    ofDiffCoord ℝ T q ∈ minUpDownPolytope T mUp mDown ↔ q ∈ rtDiffPolytope T mUp mDown := by
  have hdiff_iff : (IsMinUpWindow mUp (commitU (ofDiffCoord ℝ T q)) (commitV (ofDiffCoord ℝ T q)) ∧
        IsMinDownWindow mDown (commitU (ofDiffCoord ℝ T q)) (commitW (ofDiffCoord ℝ T q)) ∧
        ∀ t : Fin T, 0 ≤ commitV (ofDiffCoord ℝ T q) t ∧ 0 ≤ commitW (ofDiffCoord ℝ T q) t) ↔
      ∀ i, Matrix.evalOption q (rtPos T i) -
        Matrix.evalOption q (rtNeg T mUp mDown i) ≤ (rtRhs T i : ℝ) := by
    rw [isMinUpWindow_iff, isMinDownWindow_iff,
      show commitV (ofDiffCoord ℝ T q) = fun s : Fin T ↦ if 0 < s.val then
        yExt q s - yExt q ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ else 0 from
        funext fun s ↦ by simp,
      show commitW (ofDiffCoord ℝ T q) = fun s : Fin T ↦ if 0 < s.val then
        q (Sum.inr s) - q (Sum.inr ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩)
        else 0 from funext fun s ↦ by simp]
    simp_rw [windowSum_diff_eq, Sum.forall, rtPos, rtNeg, rtRhs, evalOption_rtYOpt,
      evalOption_rtZOpt, commitU_apply, ofDiffCoord_inl, Int.cast_zero, Int.cast_one]
    refine ⟨fun ⟨hU, hD, hN⟩ ↦ ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ by linarith [hU t],
        fun t ↦ by linarith [hD t]⟩, fun ⟨hV, hW, hU, hD⟩ ↦
      ⟨fun t ↦ by linarith [hU t], fun t ↦ by linarith [hD t], fun t ↦ ⟨?_, ?_⟩⟩⟩
    · by_cases ht : 0 < t.val; · have hv := (hN t).1; simp only [ht, ↓reduceIte] at hv; linarith
      · rw [fin_eq_zero ht]; simp
    · by_cases ht : 0 < t.val; · have hw := (hN t).2; simp only [ht, ↓reduceIte] at hw; linarith
      · rw [fin_eq_zero ht]; simp
    · by_cases ht : 0 < t.val <;> [simp only [ht, ↓reduceIte]; simp [ht]]; linarith [hV t]
    · by_cases ht : 0 < t.val <;> [simp only [ht, ↓reduceIte]; simp [ht]]; linarith [hW t]
  refine ⟨fun hx ↦ Matrix.mem_differencePolyhedron_iff.mpr ⟨fun j ↦ by
      have hb := box_bounds_of_mem_minUpDownPolytope hmUp hmDown hx j
      rwa [toDiffCoord_ofDiffCoord] at hb, hdiff_iff.mp hx.2⟩,
    fun hq ↦ ⟨mem_consistentSubmodule_iff.mp (ofDiffCoord_mem_consistentSubmodule ℝ T q),
      hdiff_iff.mpr (Matrix.mem_differencePolyhedron_iff.mp hq).2⟩⟩

end DifferenceRepresentation
end PaperLib.UnitCommitment
end
