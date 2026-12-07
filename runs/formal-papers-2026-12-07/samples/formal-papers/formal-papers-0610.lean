public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum

open scoped BigOperators Kronecker ComplexOrder MatrixOrder

section PauliExpansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem StandardONB.single_expansion (B : StandardONB ι) (M : Matrix ι ι ℂ) :
    M = ∑ i : Fin (Fintype.card ι ^ 2), normTrace (B.elem i * M) • B.elem i := by
  let e : (Fin 1 → ι) ≃ ι := Equiv.funUnique (Fin 1) ι
  let M1 : Matrix (Fin 1 → ι) (Fin 1 → ι) ℂ := fun u v => M (u 0) (v 0)
  have hexp := B.complex_expansion (n := 1) M1
  ext a b
  have h1 : M a b = ∑ x : Fin 1 → Fin (Fintype.card ι ^ 2),
      hsInner (B.tensorElem x) M1 * B.tensorElem x (fun _ => a) (fun _ => b) := by
    have h := congrFun (congrFun hexp (fun _ => a)) (fun _ => b)
    simpa only [M1, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h
  let eidx : (Fin 1 → Fin (Fintype.card ι ^ 2)) ≃ Fin (Fintype.card ι ^ 2) :=
    Equiv.funUnique (Fin 1) _
  have hsum : (∑ x : Fin 1 → Fin (Fintype.card ι ^ 2),
      hsInner (B.tensorElem x) M1 * B.tensorElem x (fun _ => a) (fun _ => b)) =
      ∑ i : Fin (Fintype.card ι ^ 2), normTrace (B.elem i * M) * B.elem i a b := by
    refine Fintype.sum_equiv eidx _ _ fun x => ?_
    have hte : B.tensorElem x = fun u v => B.elem (x 0) (u 0) (v 0) := by
      ext u v; simp [StandardONB.tensorElem_eq]
    have hhs : hsInner (B.tensorElem x) M1 = normTrace (B.elem (x 0) * M) := by
      rw [hsInner_eq, (B.tensorElem_isHermitian x).eq, normTrace_eq, normTrace_eq,
        Fintype.card_fun, Fintype.card_fin, pow_one]
      congr 1
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hte, M1]
      rw [Fintype.sum_equiv e _ _ (fun u => ?_)]
      exact Fintype.sum_equiv e _ _ (fun v => rfl)
    rw [hhs, hte]
    rfl
  rw [h1, hsum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

end PauliExpansion
end Papers.arxiv_2509_20350
end
