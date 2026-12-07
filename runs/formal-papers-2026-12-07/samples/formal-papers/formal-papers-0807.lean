public section

namespace Papers.arxiv_2603_05809

section AdditionAndIdentities

theorem seqQ_two_mul_of_odd (t : ℤ) {k : ℤ} (hk : Odd k) :
    seqQ t (2 * k) = 2 * seqP t k * seqQ t k := by
  rcases hk with ⟨m, rfl⟩
  rw [seqQ_two_mul, show 2 * m + 1 = m + m + 1 by ring, pellUnitZPow_add, pellUnitZPow_add,
    pellUnitZPow_one, show m + m + 1 = 2 * m + 1 by ring, seqP_two_mul_add_one,
    seqQ_two_mul_add_one]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, re_pellUnit, im_pellUnit]
  ring

end AdditionAndIdentities
end Papers.arxiv_2603_05809
end
