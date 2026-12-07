public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02834

theorem vertexVec_coord_nonneg_of_mem_conePoints (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) {k : Fin γ.dim} (hkr : k.1 < γ.r) : 0 ≤ v k := by
  rw [mem_conePoints_iff, mem_coneDelta_iff] at hv; obtain ⟨c, hc0, hcsum⟩ := hv
  have hk : (v k : ℝ) = ∑ i, c i * (vertexVec γ i k : ℝ) := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrArg (fun f : Fin γ.dim → ℝ => f k) hcsum).symm
  have hnonneg : (0 : ℝ) ≤ (v k : ℝ) := by
    rw [hk]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) ?_
    have hv_nonneg : 0 ≤ vertexVec γ i k := by
      rw [vertexVec_def]; split_ifs <;> first | decide | exact Int.natCast_nonneg _
    exact_mod_cast hv_nonneg
  exact_mod_cast hnonneg

end Papers.arxiv_2404_02834
end
