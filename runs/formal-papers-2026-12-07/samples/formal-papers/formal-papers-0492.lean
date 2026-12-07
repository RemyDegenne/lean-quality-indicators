public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability

open scoped ENNReal NNReal Topology InnerProductSpace

namespace GBMPParams

variable (P : GBMPParams)

theorem bNNReal_haarRightTime {n : ℕ} (hn : n ≠ 0) :
    P.bNNReal (P.haarRightTime n) =
      P.dyadicGrid (Nat.log 2 n + 1) (2 * (n - 2 ^ Nat.log 2 n) + 2) := by
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hge : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
  have hk2 : 2 * (n - 2 ^ Nat.log 2 n) + 2 ≤ 2 ^ (Nat.log 2 n + 1) := by
    rw [pow_succ] at hlt ⊢; omega
  ext
  simp only [haarRightTime, hk2, ↓reduceDIte, P.coe_bNNReal, coe_bInvTime,
    P.b_bInv (P.dyadicGrid_mem_Icc (Nat.log 2 n + 1) hk2)]

end GBMPParams
end Papers.arxiv_2104_06542
end
