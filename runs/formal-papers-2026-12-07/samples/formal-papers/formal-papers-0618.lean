public section

open ProbabilityTheory InformationTheory Finset

open scoped BigOperators

namespace Papers.arxiv_2603_18080

section SubsetEstimator

lemma sum_subsetSelChannel_mem_self {d s : ℕ} (hs : 1 ≤ s) (hsd : s ≤ d - 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (x : Fin d) :
    (∑ S : SubsetAlphabet d s, if x ∈ S.1 then subsetSelChannel d s lam x S else 0) =
      ssHitProb d (s : ℝ) lam := by
  have hden := ssDenom_pos hs hsd hlam
  have hch := ssChoose_pos (by omega : s ≤ d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [← Finset.sum_filter, Finset.sum_congr rfl (g := fun _ ↦
      ((d : ℝ) / ((d.choose s : ℝ) * (lam * (s : ℝ) + (d : ℝ) - (s : ℝ)))) * lam)
      fun S hS ↦ by simp [subsetSelChannel_apply, (Finset.mem_filter.mp hS).2],
    Finset.sum_const, card_subsetAlphabet_mem d s hs x, nsmul_eq_mul, ssHitProb_def]
  have hnat : (d : ℝ) * ((d - 1).choose (s - 1) : ℝ) = (s : ℝ) * (d.choose s : ℝ) := by
    exact_mod_cast choose_one_sub_nat (by omega) hs
  rw [show (d : ℝ) + (s : ℝ) * (lam - 1) = lam * (s : ℝ) + (d : ℝ) - (s : ℝ) by ring]
  field_simp [hd_pos.ne', hch.ne', hden.ne']
  rw [show ((d - 1).choose (s - 1) : ℝ) * (d : ℝ) * lam =
    lam * ((d : ℝ) * ((d - 1).choose (s - 1) : ℝ)) by ring, hnat]; ring

end SubsetEstimator
end Papers.arxiv_2603_18080
end
