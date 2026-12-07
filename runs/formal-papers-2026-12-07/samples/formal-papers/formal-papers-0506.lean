@[expose] public section

open Finset Matrix

open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2402_18387

section OneCellEquivalence

theorem compPerBsPower_one_cell {K Ntx : ℕ} (bfCbf : CbfBeamformer 1 K Ntx) (m : Fin 1) :
    let eIdx : Fin (1 * Ntx) ≃ Fin Ntx := finCongr (one_mul Ntx)
    let eK : Fin (1 * K) ≃ Fin K := finCongr (one_mul K)
    let bfComp : CompBeamformer 1 K Ntx :=
      ⟨fun k ↦ WithLp.toLp 2 (fun i ↦ bfCbf.w 0 (eK k) (eIdx i))⟩
    compPerBsPower 1 K Ntx m (compUserCov bfComp) =
      ∑ k : Fin K, Complex.re ((cbfUserCov bfCbf 0 k).trace) := by
  intro eIdx eK bfComp
  rw [compPerBsPower_def, blockSelect_one_cell, Matrix.conjTranspose_one]
  simp_rw [Matrix.one_mul, Matrix.mul_one]
  have htr (k : Fin (1 * K)) :
      Complex.re ((compUserCov bfComp k).trace) =
        Complex.re ((cbfUserCov bfCbf 0 (eK k)).trace) := by
    simp only [compUserCov_def, cbfUserCov_def, Matrix.trace, Matrix.diag, vecMulVec_apply,
      Pi.star_apply, Complex.re_sum, bfComp]
    exact eIdx.sum_comp (fun i ↦ Complex.re (bfCbf.w 0 (eK k) i * star (bfCbf.w 0 (eK k) i)))
  simp_rw [htr]
  exact eK.sum_comp (fun k ↦ Complex.re ((cbfUserCov bfCbf 0 k).trace))

end OneCellEquivalence
end Papers.arxiv_2402_18387
end
