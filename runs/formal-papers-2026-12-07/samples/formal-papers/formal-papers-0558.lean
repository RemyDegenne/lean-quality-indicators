@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_18867

open Filter Finset MeasureTheory Set Topology

open scoped ContDiff Interval Matrix

section MainIdentity

theorem rectIntegral_vandermondeProd_mul_iteratedDerivWithin_sumCoord {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f (Set.Icc (yNodes x 0) (yNodes x (Fin.last n)))) :
    rectIntegral (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)
      (fun t ↦ Lagrange.vandermondeProd t *
        iteratedDerivWithin n f (Set.Icc (yNodes x 0) (yNodes x (Fin.last n))) (sumCoord t)) =
      Lagrange.vandermondeProd x * Lagrange.dividedDiff (yNodes x) f := by
  let J : Set ℝ := Set.Icc (yNodes x 0) (yNodes x (Fin.last n))
  have hJ_uniq : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (yNodes_zero_lt_last hn hx)
  have hΩ_uniq : UniqueDiffOn ℝ (seqRect x) := uniqueDiffOn_seqRect hx
  have hΩ_int : seqRect x ⊆ closure (interior (seqRect x)) := seqRect_subset_closure_interior hx
  let φ : (Fin n → ℝ) → ℝ := fun u ↦ Lagrange.vandermondeProd u * f (sumCoord u)
  have hφ_cd : ContDiffOn ℝ n φ (seqRect x) :=
    (contDiff_vandermondeProd n).contDiffOn.mul
      (hf.comp contDiff_sumCoord.contDiffOn fun _ ht ↦ sumCoord_mem_Icc_yNodes_of_mem_seqRect ht)
  have hz : HasZeroProperty φ := hasZeroProperty_vandermondeProd_mul_comp_sumCoord f
  have hcongr : Set.EqOn
      (fun t ↦ Lagrange.vandermondeProd t * iteratedDerivWithin n f J (sumCoord t))
      (partialDerivListWithin (seqRect x) (List.finRange n) φ) (seqRect x) := fun t ht ↦
    vandermondeProd_mul_iteratedDerivWithin_sumCoord hΩ_uniq hΩ_int hJ_uniq
      (fun _ hu ↦ sumCoord_mem_Icc_yNodes_of_mem_seqRect hu) hf ht
  have hab : ∀ i : Fin n, x i.castSucc ≤ x i.succ := fun i ↦ (hx i.castSucc_lt_succ).le
  rw [rectIntegral_congr hab (by simpa only [seqRect_def] using hcongr), ← seqRect_def,
    rectIntegral_partialDerivListWithin_seqRect_of_zeroProperty hx hφ_cd hz]
  rw [Lagrange.dividedDiff_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [φ]
  rw [← yNodes_apply x i]
  have hterm : (-1 : ℝ) ^ (n - i.1) *
        (Lagrange.vandermondeProd (seqVertex x i) * f (yNodes x i)) =
      ((-1 : ℝ) ^ (n - i.1) * Lagrange.vandermondeProd (seqVertex x i)) * f (yNodes x i) := by
    ring
  rw [hterm, neg_one_pow_mul_vandermondeProd_seqVertex hx i]
  ring

end MainIdentity
end Papers.arxiv_2603_18867
end
end
