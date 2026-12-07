public section

open Asymptotics Filter Real Set

open scoped Topology

namespace PaperLib.PNat

open _root_.PNat

section CountingFormula

theorem countingFn_piatetskiShapiroSet_eq_sub_one {τ : ℝ} (hτ : 1 ≤ τ) {m : ℕ}
    (hm : ∃ k : ℕ, (k : ℝ) = (m : ℝ) ^ τ⁻¹) :
    countingFn (piatetskiShapiroSet τ) m = Nat.floor ((m : ℝ) ^ τ⁻¹) - 1 := by
  rcases hm with ⟨k, hk⟩
  rw [countingFn_piatetskiShapiroSet_eq_ceil_sub_one hτ m, ← hk, Nat.ceil_natCast,
    Nat.floor_natCast]

end CountingFormula
end PaperLib.PNat
end
