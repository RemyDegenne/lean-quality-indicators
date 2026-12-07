public section

open Function Module Set

open scoped InnerProductSpace

namespace Papers.arxiv_2108_05643

theorem minimalRep_oneDim_dichotomy {n : ℕ} {O : OrientationCone 1} {f : InputSpace 1 → ℝ}
    {S : Fin n → Breakline 1} {Δ : Fin n → ℝ} {a : InputSpace 1} {b : ℝ}
    (hStd : IsStdRep O f S Δ a b) :
    ((zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty ∧
      IsMinimalWidth n f ∧
      Nonempty (EffectiveModPerm O n f ≃ zeroSlopeOrientations (fun j ↦ (S j).1) Δ a)) ∨
    (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a = ∅ ∧
      IsMinimalWidth (n + 1) f ∧
      Nonempty (EffectiveModPerm O (n + 1) f ≃
        {p : (Fin n → ℝ) × Fin n // IsOrientationVec p.1 ∧ p.1 p.2 = 1}) ∧
      Nonempty ({p : (Fin n → ℝ) × Fin n // IsOrientationVec p.1 ∧ p.1 p.2 = 1} ≃
        (Fin (n - 1) → {x : ℝ // x = 1 ∨ x = -1}) × Fin n)) := by
  by_cases hJ : (zeroSlopeOrientations (fun j ↦ (S j).1) Δ a).Nonempty
  · exact Or.inl ⟨hJ, minimalRep_case_one hStd hJ⟩
  · right; rw [Set.not_nonempty_iff_eq_empty] at hJ
    let m₀ := O.posNormal oneDimPosNormal
    have hm₀_ne := O.ne_zero_of_mem_unitSphere (O.posNormal_mem_unitSphere oneDimPosNormal_ne_zero)
    have hnormal0 : (S ⟨0, hStd.pos_width⟩).1 = m₀ :=
      Set.mem_singleton_iff.mp (unitSphere_oneDim O ▸ hStd.normals_mem ⟨0, hStd.pos_width⟩)
    have hJm : ∃ m ∈ breaklineNormalSet S,
        (singleNormalOrientations (fun j ↦ (S j).1) Δ a m).Nonempty :=
      ⟨m₀, mem_breaklineNormalSet_iff.mpr ⟨⟨0, hStd.pos_width⟩, hnormal0⟩,
        (singleNormalOrientations_oneDim (fun j ↦ (S j).1) Δ a hm₀_ne).2⟩
    have hMin := (minimalRep_case_two hStd hJ hJm).1
    exact ⟨hJ, hMin, ⟨minimalRepOneDimCaseTwoEquiv hStd hJ hMin⟩,
      ⟨oneDimFixedSignOrientationEquiv hStd.pos_width⟩⟩

end Papers.arxiv_2108_05643
end
