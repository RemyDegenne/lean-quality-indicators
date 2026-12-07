public section

namespace Matrix

section Suslin

variable {R : Type*} [CommRing R]

lemma suslinGL_def {k : ℕ} (v w : Fin (k + 2) → R) (h : v ⬝ᵥ w = 1) :
    suslinGL v w h =
      ⟨suslinMatrix v w, (suslinMatrix w v)ᵀ,
        by rw [suslinMatrix_mul_transpose_swap, h, one_smul],
        by rw [transpose_swap_mul_suslinMatrix, h, one_smul]⟩ := (rfl)

end Suslin
end Matrix
end
