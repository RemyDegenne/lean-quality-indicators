public section

namespace Papers.arxiv_2410_04644

open Finset MvPolynomial DirectSum

open scoped BigOperators

theorem evenRowAltCharSumUnbounded_eq_evenColCharSumUnbounded {n : ℕ} (lam : n.Partition) :
    evenRowAltCharSumUnbounded lam = evenColCharSumUnbounded lam := by
  rw [evenRowAltCharSumUnbounded_def, evenColCharSumUnbounded_def]
  refine Finset.sum_bij (fun μ _ ↦ μ.conjugate) ?_ ?_ ?_ ?_
  · intro μ hμ
    exact (conjugate_mem_evenColPartitionsUnbounded_iff μ).mpr hμ
  · intro μ₁ _ μ₂ _ h
    have hc := congrArg Nat.Partition.conjugate h
    simpa only [Nat.Partition.conjugate_conjugate] using hc
  · intro ν hν
    refine ⟨ν.conjugate, ?_, Nat.Partition.conjugate_conjugate ν⟩
    exact (conjugate_mem_evenRowPartitionsUnbounded_iff ν).mpr hν
  · intro μ _
    exact evAltCharRowSum_eq_evCharRowSum_conjugate lam μ

end Papers.arxiv_2410_04644
end
