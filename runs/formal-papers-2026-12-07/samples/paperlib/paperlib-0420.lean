@[expose] public section

open Filter

open scoped BigOperators Topology

namespace Combinatorics

section NormedFieldGap

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

theorem tsum_sumLeastGapWeight_mul_pow_eq_of_summable {α : ℕ → ℕ} {P : ℕ → Prop}
    (hinf : Set.Infinite {m : ℕ | 0 < m ∧ P m ∧ 0 < α m}) {r : ℕ} (hr : 0 < r) {w : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1)
    (hw : Summable (fun m : ℕ ↦ @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
      ((w m : ℝ) * ‖q‖ ^ gapPrefixWeight α P r m) 0)) :
    (∑' n : ℕ, (sumLeastGapWeight α P hinf r hr w n : 𝕜) * q ^ n) =
      (∑' m : ℕ, @ite _ (0 < m ∧ P m ∧ 0 < α m) (Classical.dec _)
        ((w m : 𝕜) * q ^ gapPrefixWeight α P r m * (1 - q ^ (r * α m * m))) 0) *
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ := by
  have hprod := (summable_norm_gapKernelTerm hα hq hw).of_norm
  have hswap := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hprod
  rw [tsum_congr fun n ↦ (tsum_gapKernelTerm_eq α P hinf hr w q n).symm,
    (hswap.tsum_comm' (f := fun n m ↦ gapKernelTerm α P r w q m n)
      (fun n ↦ hswap.comp_injective (i := fun m : ℕ ↦ (n, m)) (fun _ _ h ↦ (Prod.mk.inj h).2))
      (fun m ↦ hprod.comp_injective (i := fun n : ℕ ↦ (m, n))
        (fun _ _ h ↦ (Prod.mk.inj h).2))).symm,
    ← tsum_mul_right]
  exact tsum_congr (tsum_gapKernelTerm_row hα hq)

end NormedFieldGap
end Combinatorics
end
