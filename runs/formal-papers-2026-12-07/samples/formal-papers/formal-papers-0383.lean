namespace Papers.arxiv_2106_00336

open AlgebraVariety

open scoped Matrix Papers.arxiv_2106_00336

public section

section Sec144

theorem L3s_03_autMatrix_det (x u y v z t : ℂ) :
    (L3s_03_autMatrix x u y v z t).det = (x * v - y * u) ^ 2 := by
  conv_lhs => rw [L3s_03_autMatrix_def, Matrix.det_fin_three]; simp
  ring

end Sec144
end
end Papers.arxiv_2106_00336
