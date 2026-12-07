@[expose] public section

namespace Papers.arxiv_2105_08274

section ExplicitFormulas

theorem sylvesterSum_three_seventeen_neg_sqrt_two :
    sylvesterSum (by decide : Nat.Coprime 3 17) (-Real.sqrt 2) 1 =
      1129197 - 255082 * Real.sqrt 2 := by
  have hsq : (-Real.sqrt 2) ^ 2 = 2 := by
    rw [neg_sq]
    exact Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h := sylvesterSum_three_seventeen_of_sq_eq_two hsq (by linarith) (by linarith)
  linarith

end ExplicitFormulas
end Papers.arxiv_2105_08274
end
