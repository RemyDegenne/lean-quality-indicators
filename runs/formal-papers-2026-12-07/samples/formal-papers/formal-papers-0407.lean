public section

namespace Papers.arxiv_2604_11715

open Filter Function MeasureTheory Matrix Set Asymptotics

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology

section KoopmanLossGradient

variable {X : Type*} {N M : ℕ}

theorem matC_witness_zero : matC witnessDict id witnessTimes 0 0 =
      Matrix.diagonal (fun i : Fin 2 ↦ ((![(1 / 2 : ℝ), 2] i : ℝ) : ℂ)) := by
  ext i j
  rw [matC_def, koopmanLossMatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [witnessDict_def, witnessTimes_def]

end KoopmanLossGradient
end Papers.arxiv_2604_11715
end
