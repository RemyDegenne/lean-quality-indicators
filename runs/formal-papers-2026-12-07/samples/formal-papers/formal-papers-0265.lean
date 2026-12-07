public section

namespace Papers.arxiv_2205_03765

section ConcreteExamples

theorem assocSymbolicPow_two_eq_pow_figFour :
    assocSymbolicPow (MvPolynomial.weightedEdgeIdeal ℚ figFourDigraph figFourWeight) 2 =
      MvPolynomial.weightedEdgeIdeal ℚ figFourDigraph figFourWeight ^ 2 := by
  have hD := isWeightedOrientedGraph_figFour
  rw [(isMonomialIdeal_assocSymbolicPow_weightedEdgeIdeal ℚ hD 2).ext_iff
    ((MvPolynomial.isMonomialIdeal_weightedEdgeIdeal ℚ figFourDigraph figFourWeight).pow 2)]
  intro β; refine ⟨fun hβ ↦ ?_, fun hβ ↦ pow_le_assocSymbolicPow _ 2 hβ⟩
  have hstr_emp : ∀ {C : Set (Fin 6)}, IsVertexCover figFourDigraph C →
      (∀ x : Fin 6, x ∉ coverL3 figFourDigraph C) →
      IsStrongVertexCover figFourDigraph figFourWeight C :=
    fun hvc hL3 ↦ isStrongVertexCover_iff.mpr ⟨hvc, fun x hx ↦ False.elim (hL3 x hx)⟩
  have hC0235 : IsStrongVertexCover figFourDigraph figFourWeight {0, 2, 3, 5} := hstr_emp
    (isVertexCover_iff.mpr fun u v huv ↦ by
      rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at huv ⊢)
    (fun x hx ↦ by
      rw [mem_coverL3_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx)
  have hC0234 : IsStrongVertexCover figFourDigraph figFourWeight {0, 2, 3, 4} := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_iff.mpr fun u v huv ↦ ?_, fun x hx ↦ ?_⟩
    · rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at huv ⊢
    · rw [mem_coverL3_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx
      exact isSVCSupported_iff.mpr ⟨4, by simp [figFourDigraph_adj],
        .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figFourDigraph_adj],
          5, by simp [figFourDigraph_adj], by simp⟩), by decide⟩
  have hC1235 : IsStrongVertexCover figFourDigraph figFourWeight {1, 2, 3, 5} := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_iff.mpr fun u v huv ↦ ?_, fun x hx ↦ ?_⟩
    · rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at huv ⊢
    · rw [mem_coverL3_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx
      exact isSVCSupported_iff.mpr ⟨1, by simp [figFourDigraph_adj],
        .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figFourDigraph_adj],
          0, by simp [figFourDigraph_adj], by simp⟩), by decide⟩
  have hC1234 : IsStrongVertexCover figFourDigraph figFourWeight {1, 2, 3, 4} := by
    rw [isStrongVertexCover_iff]
    refine ⟨isVertexCover_iff.mpr fun u v huv ↦ ?_, fun x hx ↦ ?_⟩
    · rcases fin6_cases u with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases v with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at huv ⊢
    · rw [mem_coverL3_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx
      · exact isSVCSupported_iff.mpr ⟨1, by simp [figFourDigraph_adj],
          .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figFourDigraph_adj],
            0, by simp [figFourDigraph_adj], by simp⟩), by decide⟩
      · exact isSVCSupported_iff.mpr ⟨4, by simp [figFourDigraph_adj],
          .inl (mem_coverL2_iff.mpr ⟨by simp, by simp [figFourDigraph_adj],
            5, by simp [figFourDigraph_adj], by simp⟩), by decide⟩
  have h0235 : 2 ≤ β 0 + β 2 + β 5 ∨ (1 ≤ β 0 + β 2 + β 5 ∧ 2 ≤ β 3) ∨ 4 ≤ β 3 := by
    obtain ⟨γ₁, γ₂, h₁, h₂, hle⟩ := mem_coverIrreducibleIdeal_two_elim hD hC0235
      (P := fun γ ↦ 1 ≤ γ 0 + γ 2 + γ 5 ∨ 2 ≤ γ 3)
      (fun γ x hx h ↦ by
        rw [mem_coverL1_iff] at hx
        rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [figFourDigraph_adj] at hx <;> omega)
      (fun γ x hx h ↦ by
        have hm : x ∈ ({0, 2, 3, 5} : Set (Fin 6)) :=
          hx.elim (coverL2_subset _ _ ·) (coverL3_subset _ _ ·)
        rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [figFourWeight] at hm h <;> omega) hβ
    have h0 := hle 0; have h2 := hle 2; have h3 := hle 3; have h5 := hle 5
    simp only [Finsupp.add_apply] at h0 h2 h3 h5; omega
  obtain ⟨a₁, a₂, ha₁, ha₂, hleA⟩ := mem_assocSymbolicPow_two_elim hD hC0234
    (P := fun γ ↦ 1 ≤ γ 0 ∨ 1 ≤ γ 2 ∨ 2 ≤ γ 4 ∨ (1 ≤ γ 4 ∧ 2 ≤ γ 3))
    (fun α₁ α₂ h hp ↦ by
      have := h 0; have := h 2; have := h 3; have := h 4; omega)
    (fun x hx ↦ by
      rw [mem_coverL1_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx; simp)
    (fun x hx ↦ by
      rw [mem_coverL2_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj, figFourWeight] at hx ⊢)
    (fun x y hxy ↦ by
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hxy <;>
        simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]) hβ
  have hA := figFour_hA (hleA 0) (hleA 2) (hleA 3) (hleA 4) ha₁ ha₂
  clear a₁ a₂ ha₁ ha₂ hleA
  obtain ⟨b₁, b₂, hb₁, hb₂, hleB⟩ := mem_assocSymbolicPow_two_elim hD hC1235
    (P := fun γ ↦ 1 ≤ γ 5 ∨ 2 ≤ γ 1 ∨ 2 ≤ γ 3 ∨ (1 ≤ γ 1 ∧ 1 ≤ γ 2))
    (fun α₁ α₂ h hp ↦ by
      have := h 1; have := h 2; have := h 3; have := h 5; omega)
    (fun x hx ↦ by
      rw [mem_coverL1_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx; simp)
    (fun x hx ↦ by
      rw [mem_coverL2_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj, figFourWeight] at hx ⊢)
    (fun x y hxy ↦ by
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hxy <;>
        simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]) hβ
  have hB := figFour_hB (hleB 1) (hleB 2) (hleB 3) (hleB 5) hb₁ hb₂
  clear b₁ b₂ hb₁ hb₂ hleB
  obtain ⟨c₁, c₂, hc₁, hc₂, hleC⟩ := mem_assocSymbolicPow_two_elim hD hC1234
    (P := fun γ ↦ 2 ≤ γ 1 ∨ 2 ≤ γ 4 ∨ (1 ≤ γ 1 ∧ 1 ≤ γ 2) ∨
      (1 ≤ γ 2 ∧ 2 ≤ γ 3) ∨ (1 ≤ γ 4 ∧ 2 ≤ γ 3))
    (fun α₁ α₂ h hp ↦ by
      have := h 1; have := h 2; have := h 3; have := h 4; omega)
    (fun x hx ↦ by
      rw [mem_coverL1_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hx)
    (fun x hx ↦ by
      rw [mem_coverL2_iff] at hx
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj, figFourWeight] at hx ⊢)
    (fun x y hxy ↦ by
      rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases fin6_cases y with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [figFourDigraph_adj] at hxy <;>
        simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]) hβ
  have hC := figFour_hC (hleC 1) (hleC 2) (hleC 3) (hleC 4) hc₁ hc₂
  clear c₁ c₂ hc₁ hc₂ hleC
  have hmk : ∀ {u₁ v₁ u₂ v₂ : Fin 6}, figFourDigraph.Adj u₁ v₁ → figFourDigraph.Adj u₂ v₂ →
      (∀ i : Fin 6, (MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ +
        MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂) i ≤ β i) →
      MvPolynomial.monomial β (1 : ℚ) ∈
        MvPolynomial.weightedEdgeIdeal ℚ figFourDigraph figFourWeight ^ 2 :=
    fun ha₁' ha₂' h ↦ mem_weightedEdgeIdeal_sq_of_adj ha₁' ha₂' h
  have h01 : figFourDigraph.Adj 0 1 := by simp [figFourDigraph_adj]
  have h12 : figFourDigraph.Adj 1 2 := by simp [figFourDigraph_adj]
  have h23 : figFourDigraph.Adj 2 3 := by simp [figFourDigraph_adj]
  have h43 : figFourDigraph.Adj 4 3 := by simp [figFourDigraph_adj]
  have h54 : figFourDigraph.Adj 5 4 := by simp [figFourDigraph_adj]
  have hedge : ∀ {u₁ v₁ u₂ v₂ : Fin 6}, figFourDigraph.Adj u₁ v₁ → figFourDigraph.Adj u₂ v₂ →
      (MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 0 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 0 ≤ β 0 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 1 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 1 ≤ β 1 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 2 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 2 ≤ β 2 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 3 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 3 ≤ β 3 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 4 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 4 ≤ β 4 ∧
        MvPolynomial.weightedEdgeExponent figFourWeight u₁ v₁ 5 +
          MvPolynomial.weightedEdgeExponent figFourWeight u₂ v₂ 5 ≤ β 5) →
      MvPolynomial.monomial β (1 : ℚ) ∈
        MvPolynomial.weightedEdgeIdeal ℚ figFourDigraph figFourWeight ^ 2 := by
    intro u₁ v₁ u₂ v₂ ha₁' ha₂' ⟨p0, p1, p2, p3, p4, p5⟩
    refine hmk ha₁' ha₂' fun i ↦ ?_
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Finsupp.add_apply] <;> assumption
  rcases figFour_exists_edge_pair h0235 hA hB hC with
    ⟨p0, p1⟩ | ⟨p0, p1, p2⟩ | ⟨p0, p1, p2, p3⟩ | ⟨p0, p1, p3, p4⟩ | ⟨p0, p1, p4, p5⟩ |
    ⟨p1, p2⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3, p4⟩ | ⟨p1, p2, p4, p5⟩ | ⟨p2, p3⟩ |
    ⟨p2, p3, p4⟩ | ⟨p2, p3, p4, p5⟩ | ⟨p3, p4⟩ | ⟨p3, p4, p5⟩ | ⟨p4, p5⟩
  · exact hedge h01 h01 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h01 h12 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h01 h23 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h01 h43 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h01 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h12 h12 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h12 h23 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h12 h43 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h12 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h23 h23 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h23 h43 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h23 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h43 h43 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h43 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)
  · exact hedge h54 h54 (by simp [MvPolynomial.weightedEdgeExponent_def, figFourWeight]; omega)

end ConcreteExamples
end Papers.arxiv_2205_03765
end
