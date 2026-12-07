namespace Papers.arxiv_2506_13033

open Set

public theorem two_mul_quadSigma_le_localAccSigmaV3 {γ : ℝ} (hγ : 1 < γ) {κBar : ℝ}
    (hκ : 3 / 2 ≤ κBar) :
    let δm := min (1 / 2 : ℝ) ((γ - 1) / 2)
    let δu := δm / 2
    2 * quadSigma γ δm δu κBar ≤ localAccSigmaV3 γ := by
  intro δm δu
  have hδm_pos : 0 < δm := lt_min (by norm_num) (by linarith)
  have hδm_le_half : δm ≤ 1 / 2 := min_le_left _ _
  have hδu_pos : 0 < δu := by dsimp [δu]; linarith
  set δl := (1 + δm) / (1 + δu) - 1
  have hδl_pos : 0 < δl := by
    dsimp [δl]
    rw [sub_pos, one_lt_div (by linarith)]
    dsimp [δu]; linarith
  have h1δl_le : 1 + δl ≤ κBar := by
    have h1 : 1 + δl ≤ 1 + δm := by
      dsimp [δl]
      have : (1 + δm) / (1 + δu) ≤ 1 + δm := div_le_self (by linarith) (by linarith)
      linarith
    linarith
  have hsup := le_csSup (bddAbove_sigmaPhi hδu_pos hδl_pos)
    (mem_image_of_mem (sigmaPhi δu δl) h1δl_le)
  rw [quadSigma_def, localAccSigmaV3_def]
  dsimp only
  exact mul_le_mul_of_nonneg_left (max_le_max_left _ (max_le_max_left _ hsup)) (by norm_num)

end Papers.arxiv_2506_13033
