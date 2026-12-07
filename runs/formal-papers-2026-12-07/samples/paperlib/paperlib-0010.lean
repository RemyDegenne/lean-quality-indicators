@[expose] public section

noncomputable section

open MeasureTheory Filter Set

open scoped Matrix Topology

namespace ProbabilityTheory

section GramAndWeights

theorem sum_sub_pow_mul_lpeWeight_eq_zero {ι : Type*} {k : ℕ} {s : Finset ι} {wt t : ι → ℝ}
    {h x : ℝ} (hdet : IsUnit (lpeGramMatrix k s wt t h x).det) (hh : h ≠ 0)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    ∑ i ∈ s, (t i - x) ^ r * lpeWeight k s wt t h x i = 0 := by
  let rFin : Fin (k + 1) := ⟨r, Nat.lt_succ_of_le hrk⟩
  have hsum := sum_lpeBasisVec_mul_lpeWeight k s wt t hdet rFin
  rw [show lpeBasisVec k 0 rFin = 0 by simp [rFin, zero_pow (Nat.ne_of_gt hr1)]] at hsum
  have hfactor : ∀ i ∈ s, (t i - x) ^ r * lpeWeight k s wt t h x i =
      (h ^ r * (r.factorial : ℝ)) *
        (lpeBasisVec k ((t i - x) / h) rFin * lpeWeight k s wt t h x i) := fun i _ ↦ by
    simp only [lpeBasisVec_apply, rFin, div_pow]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r), pow_ne_zero r hh]
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum, hsum, mul_zero]

end GramAndWeights
end ProbabilityTheory
end
end
