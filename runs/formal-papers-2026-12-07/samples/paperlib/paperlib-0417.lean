@[expose] public section

namespace Matrix

section CramerSwap

theorem det_mul_inv_mul_submatrix_apply {R m n r : Type*} [CommRing R] [Fintype r]
    [DecidableEq r] {A : Matrix m n R} {S : r → m} {T : r → n}
    (hdet : IsUnit (A.submatrix S T).det) (k : r) (j : n) :
    (A.submatrix S T).det * ((A.submatrix S T)⁻¹ * A.submatrix S id) k j =
      (A.submatrix S (Function.update T k j)).det := by
  let M : Matrix r r R := A.submatrix S T
  let b : r → R := fun i ↦ A (S i) j
  have hmul : ((M⁻¹ * A.submatrix S id) k j) = (M⁻¹ *ᵥ b) k := by
    simp [Matrix.mul_apply, mulVec, dotProduct, b]
  have hupd : M.updateCol k b = A.submatrix S (Function.update T k j) := by
    ext i l
    by_cases hlk : l = k
    · subst hlk
      simp [M, b]
    · simp [M, hlk]
  have hcramer := congr_fun (M.det_smul_inv_mulVec_eq_cramer b hdet) k
  simpa only [Pi.smul_apply, smul_eq_mul, ← hmul, cramer_apply, hupd] using hcramer

end CramerSwap
end Matrix
end
