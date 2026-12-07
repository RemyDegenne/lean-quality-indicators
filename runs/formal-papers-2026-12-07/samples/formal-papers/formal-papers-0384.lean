public section

open Filter MeasureTheory Metric Set Topology

open scoped InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2503_09471

section GeneratingNonflatNormal

section SolidAndGeneratingNormed

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

theorem exists_isNonflatCone_of_isGenerating [CompleteSpace H] {K : ProperCone ℝ H}
    (hsal : K.IsSalient) (hgen : IsGeneratingProperCone K) :
    ∃ aK : ℝ, IsNonflatCone K aK := by
  let po : PartialOrder H :=
    { le := fun x y ↦ y - x ∈ K
      le_refl := fun x ↦ by simp
      le_trans := fun x y z hxy hyz ↦ by
        simpa [sub_add_sub_cancel] using K.add_mem hyz hxy
      le_antisymm := fun x y hxy hyx ↦ by
        have h0 := hsal hxy (by simpa using hyx)
        exact (sub_eq_zero.mp h0).symm }
  let oam : @IsOrderedAddMonoid H _ po.toPreorder :=
    let _ := po
    { add_le_add_left := fun a b (hab : b - a ∈ K) c ↦ by
        change b + c - (a + c) ∈ K
        rwa [add_sub_add_right_eq_sub] }
  let psm : @PosSMulMono ℝ H _ _ po.toPreorder _ :=
    { smul_le_smul_of_nonneg_left := fun c hc b₁ b₂ (hb : b₂ - b₁ ∈ K) ↦ by
        change c • b₂ - c • b₁ ∈ K
        rw [← smul_sub]
        exact K.smul_mem hb hc }
  have hclosed : IsClosed {x : H | @LE.le H po.toLE 0 x} := by
    have heq : {x : H | @LE.le H po.toLE 0 x} = K := by
      ext x; change x - 0 ∈ K ↔ x ∈ K; rw [sub_zero]
    rw [heq]
    exact K.isClosed
  have hgen' : @IsGeneratingCone H _ po.toPreorder := fun x ↦ by
    obtain ⟨xp, hxp, xn, hxn, rfl⟩ := hgen x
    refine ⟨xp, xn, ?_, ?_, rfl⟩
    · change xp - 0 ∈ K; rwa [sub_zero]
    · change xn - 0 ∈ K; rwa [sub_zero]
  obtain ⟨c, hc, hdecomp⟩ :=
    @exists_decomp_norm_le_of_isGeneratingCone H _ _ _ po.toPreorder oam psm hclosed hgen'
  refine ⟨c, hc, fun x ↦ ?_⟩
  obtain ⟨xp, xn, hxp, hxn, rfl, hnorm⟩ := hdecomp x
  have hxp' : xp ∈ K := by change xp - 0 ∈ K at hxp; rwa [sub_zero] at hxp
  have hxn' : xn ∈ K := by change xn - 0 ∈ K at hxn; rwa [sub_zero] at hxn
  exact ⟨xp, hxp', xn, hxn', rfl, by linarith [norm_nonneg xn], by linarith [norm_nonneg xp]⟩

end SolidAndGeneratingNormed
end GeneratingNonflatNormal
end Papers.arxiv_2503_09471
end
