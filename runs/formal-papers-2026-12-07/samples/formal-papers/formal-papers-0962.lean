public section

namespace Papers.arxiv_2411_03216

open Finset Matrix Filter

theorem cp_sign_split_lower_bound {m k : ℕ} (hk : k ≤ m) {τ : ℝ} (hτ0 : 0 < τ)
    {u v : EuclideanSpace ℝ (Fin m)} (huv : ∀ i : Fin m, u i + v i = 1)
    (hu : ∀ i : Fin m, 0 ≤ u i)
    (hv_neg : ∀ i : Fin m, i.val < k → v i ≤ 0)
    (hv_nonneg : ∀ i : Fin m, k ≤ i.val → 0 ≤ v i) :
    let I_neg := Finset.univ.filter (fun i : Fin m ↦ i.val < k)
    (m : ℝ) - 2 * ∑ i ∈ I_neg, v i -
      τ * Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) ≤
      cpObjective τ (joinPair u v) ∧
    (cpObjective τ (joinPair u v) =
      (m : ℝ) - 2 * ∑ i ∈ I_neg, v i -
        τ * Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) ↔
      ∀ i : Fin m, k ≤ i.val → (u i = 1 ∧ v i = 0) ∨ (u i = 0 ∧ v i = 1)) := by
  intro I_neg
  let I_pos := Finset.univ.filter (fun i : Fin m ↦ k ≤ i.val)
  have hcard_neg : I_neg.card = k := card_filter_val_lt hk
  have hcard_pos : I_pos.card = m - k := by
    have hcompl : I_pos = I_negᶜ := by
      ext i
      simp [I_pos, I_neg]
    rw [hcompl, Finset.card_compl, Fintype.card_fin, hcard_neg]
  have hl1 : l1Norm (joinPair u v) = (m : ℝ) - 2 * ∑ i ∈ I_neg, v i := by
    rw [l1Norm_joinPair, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.val < k)]
    have hneg_sum : ∑ i ∈ I_neg, (|u i| + |v i|) =
        ∑ i ∈ I_neg, (1 - 2 * v i) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i.val < k := (Finset.mem_filter.mp hi).2
      have hvi : v i ≤ 0 := hv_neg i hlt
      have hui : u i = 1 - v i := by linarith [huv i]
      rw [abs_of_nonneg (hu i), abs_of_nonpos hvi, hui]
      ring
    have hpos_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬i.val < k), (|u i| + |v i|) =
        ((m - k : ℕ) : ℝ) := by
      have hfilt : Finset.univ.filter (fun i : Fin m ↦ ¬i.val < k) = I_pos := by
        ext i; simp [I_pos]
      rw [hfilt]
      have hterm : ∀ i ∈ I_pos, |u i| + |v i| = 1 := fun i hi ↦ by
        have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
        rw [abs_of_nonneg (hu i), abs_of_nonneg (hv_nonneg i hge), huv i]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_pos, nsmul_eq_mul, mul_one]
    rw [hneg_sum, hpos_sum, Finset.sum_sub_distrib, Finset.sum_const, hcard_neg,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Nat.cast_sub hk]
    ring
  have hsq_split : l2Norm (joinPair u v) ^ 2 =
      ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2) + ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) := by
    rw [l2Norm_sq_joinPair, l2Norm_sq_eq_sum_sq, l2Norm_sq_eq_sum_sq, ← Finset.sum_add_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m ↦ i.val < k)]
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ ¬i.val < k) = I_pos := by
      ext i; simp [I_pos]
    rw [hfilt]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i.val < k := (Finset.mem_filter.mp hi).2
    have hui : u i = 1 - v i := by linarith [huv i]
    rw [hui]
  have hpos_sq_le : ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) ≤ ((m - k : ℕ) : ℝ) := by
    have hterm : ∀ i ∈ I_pos, u i ^ 2 + v i ^ 2 ≤ 1 := fun i hi ↦ by
      have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
      have h1 := neg_sq_sub_sq_ge_neg_one (huv i) (hu i) (hv_nonneg i hge)
      linarith
    calc
      ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) ≤ ∑ _i ∈ I_pos, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = ((m - k : ℕ) : ℝ) := by simp [hcard_pos]
  have hl2_le : l2Norm (joinPair u v) ≤
      Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) := by
    rw [← Real.sqrt_sq (l2Norm_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    linarith
  refine ⟨?_, ?_⟩
  · rw [cpObjective_def, hl1]
    nlinarith
  · rw [cpObjective_def, hl1]
    constructor
    · intro heq
      have hl2_eq : l2Norm (joinPair u v) =
          Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) := by
        have hmul : τ * l2Norm (joinPair u v) =
            τ * Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) := by
          linarith
        exact mul_left_cancel₀ (ne_of_gt hτ0) hmul
      have hl2_sq_eq : l2Norm (joinPair u v) ^ 2 =
          (m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2) := by
        rw [hl2_eq, Real.sq_sqrt (by positivity)]
      have hpos_eq : ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) = ∑ _i ∈ I_pos, (1 : ℝ) := by
        simp only [Finset.sum_const, hcard_pos, nsmul_eq_mul, mul_one]
        linarith
      have hall := (Finset.sum_eq_sum_iff_of_le fun i hi ↦ by
        have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
        have h1 := neg_sq_sub_sq_ge_neg_one (huv i) (hu i) (hv_nonneg i hge)
        linarith).mp hpos_eq
      intro i hge
      have hi : i ∈ I_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩
      have h1 : -u i ^ 2 - v i ^ 2 = -1 := by linarith [hall i hi]
      exact (neg_sq_sub_sq_eq_neg_one_iff (huv i) (hu i) (hv_nonneg i hge)).mp h1
    · intro hbin
      have hpos_eq : ∑ i ∈ I_pos, (u i ^ 2 + v i ^ 2) = ((m - k : ℕ) : ℝ) := by
        have hterm : ∀ i ∈ I_pos, u i ^ 2 + v i ^ 2 = 1 := fun i hi ↦ by
          have hge : k ≤ i.val := (Finset.mem_filter.mp hi).2
          rcases hbin i hge with h1 | h2
          · rcases h1 with ⟨hu1, hv0⟩; simp [hu1, hv0]
          · rcases h2 with ⟨hu0, hv1⟩; simp [hu0, hv1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_pos, nsmul_eq_mul, mul_one]
      have hl2_eq : l2Norm (joinPair u v) =
          Real.sqrt ((m - k : ℕ) + ∑ i ∈ I_neg, ((1 - v i) ^ 2 + v i ^ 2)) := by
        rw [← Real.sqrt_sq (l2Norm_nonneg _), hsq_split, hpos_eq]
        ring_nf
      rw [hl2_eq]

end Papers.arxiv_2411_03216
end
