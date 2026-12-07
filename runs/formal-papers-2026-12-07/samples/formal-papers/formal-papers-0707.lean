public section

namespace Papers.arxiv_2404_15354

open MeasureTheory Polynomial Matrix

open scoped Matrix.Norms.Frobenius

@[simp] theorem polyApproxErrorDisc_eval_of_mem_degreeLE {n : ℕ} (D : ℕ) (lam : Fin n → ℝ)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) :
    polyApproxErrorDisc D lam (fun x ↦ P.eval x) = 0 := by
  rw [polyApproxErrorDisc_def]
  have h0 : (fun i ↦ (lsePolyDisc D lam (fun x ↦ P.eval x)).eval (lam i) - P.eval (lam i)) = 0 := by
    ext i
    simp [eval_lsePolyDisc_of_mem_degreeLE D lam hP i]
  simp [h0]

end Papers.arxiv_2404_15354
end
