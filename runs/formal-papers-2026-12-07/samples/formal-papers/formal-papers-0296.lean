@[expose] public section

namespace Papers.arxiv_2208_06444

open Matrix

@[simp] theorem projRhs_smul {n m : ℕ} (r : Fin n) (a : ℝ) (x : Fin n ⊕ Fin m → ℝ) :
    projRhs r (a • x) = a • projRhs r x := rfl

end Papers.arxiv_2208_06444
end
