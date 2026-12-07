public section

namespace Papers.arxiv_2308_13189

open Cslib

theorem sliceOffset_add_self_lt_slots {Cx Cw k p : ℕ} (hEven : Even Cw) (hCw : 2 ≤ Cw)
    (hCx : Cx = k * Cw) (c' : Fin Cx) (hslice : sliceOf Cx Cw c'.val = p) :
    sliceOffset Cx Cw p c'.val + c'.val < falconPackedSlots Cx Cw := by
  rcases hEven with ⟨m, rfl⟩
  have hm : 1 ≤ m := by omega
  have hCw_half : (m + m) / 2 = m := by omega
  have hCx_half : Cx / 2 = k * m := half_mul_even hCx
  have hhs : pairIndex Cx c'.val / m = p := by
    rwa [sliceOf_even] at hslice
  set t := pairIndex Cx c'.val
  have hpm_add : (p + 1) * m = p * m + m := by ring
  have ht_lt : t < p * m + m := by
    have := Nat.lt_mul_div_succ t hm
    rw [hhs] at this
    have hcomm : m * (p + 1) = (p + 1) * m := Nat.mul_comm _ _
    omega
  have ht_ge : p * m ≤ t := by
    rw [← hhs]; exact Nat.div_mul_le_self t m
  have hshift := sliceOffset_add_shift (k := k) ⟨m, rfl⟩ hCw hCx c' hslice
  rw [hCw_half] at hshift
  rw [falconPackedSlots_even]
  by_cases hge : Cx / 2 ≤ c'.val
  · rw [falconOffset_of_ge hge] at hshift
    have ht_eq : t = Cx - 1 - c'.val := pairIndex_of_ge hge
    rw [← ht_eq] at hshift
    have hrem_le : t - p * m ≤ m - 1 := by omega
    have hmul : (Cx + 2) * (t - p * m) ≤ (Cx + 2) * (m - 1) := Nat.mul_le_mul_left _ hrem_le
    have hsub : (Cx + 2) * (p * m) + (Cx + 2) * (t - p * m) = (Cx + 2) * t := by
      have : p * m + (t - p * m) = t := by omega
      calc
        (Cx + 2) * (p * m) + (Cx + 2) * (t - p * m) = (Cx + 2) * (p * m + (t - p * m)) := by ring
        _ = (Cx + 2) * t := by rw [this]
    have hcomm : (m - 1) * (Cx + 2) = (Cx + 2) * (m - 1) := Nat.mul_comm _ _
    omega
  · rw [falconOffset_of_lt (by omega)] at hshift
    have ht_eq : t = c'.val := pairIndex_of_lt (by omega)
    have hrew : Cx + c'.val * (Cx + 1) + c'.val = (Cx + 2) * c'.val + Cx := by ring
    have hrem_le : c'.val - p * m ≤ m - 1 := by omega
    have hmul : (Cx + 2) * (c'.val - p * m) ≤ (Cx + 2) * (m - 1) := Nat.mul_le_mul_left _ hrem_le
    have hsub : (Cx + 2) * (p * m) + (Cx + 2) * (c'.val - p * m) = (Cx + 2) * c'.val := by
      have : p * m + (c'.val - p * m) = c'.val := by omega
      calc
        (Cx + 2) * (p * m) + (Cx + 2) * (c'.val - p * m) =
            (Cx + 2) * (p * m + (c'.val - p * m)) := by ring
        _ = (Cx + 2) * c'.val := by rw [this]
    have hcomm : (m - 1) * (Cx + 2) = (Cx + 2) * (m - 1) := Nat.mul_comm _ _
    omega

end Papers.arxiv_2308_13189
end
