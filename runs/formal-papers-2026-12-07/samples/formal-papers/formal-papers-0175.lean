public section

namespace Papers.arxiv_2401_13773

open Optimization.KnapsackCover

section LinearLiftingFamily

lemma linearLiftingFn_mem_Icc {ι : Type*} [DecidableEq ι] {a : ι → ℕ} {b : ℕ}
    {C : Finset ι} (hC : IsMinimalCover a b C) {k : ℝ} (hk0 : 0 ≤ k)
    (hk1 : k * guRho a b C 1 ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    linearLiftingFn a b C k z ∈ Set.Icc (0 : ℝ) ((C.card : ℝ) - 1) :=
  ⟨linearLiftingFn_nonneg hC hk0 hk1 hz,
    (linearLiftingFn_le_liftingFn hC hk0 hk1 hz).trans (liftingFn_le_card_sub_one a b C z)⟩

end LinearLiftingFamily
end Papers.arxiv_2401_13773
end
