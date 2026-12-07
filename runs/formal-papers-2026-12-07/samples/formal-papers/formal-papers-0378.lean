@[expose] public section

namespace Papers.arxiv_2502_03345

section AlternatingSumAndMaxLen

@[simp]
lemma altSum_zero {m n : ℕ} : altSum (0 : Fin n → ZMod m) = 0 := (altSumHom m n).map_zero

end AlternatingSumAndMaxLen
end Papers.arxiv_2502_03345
end
