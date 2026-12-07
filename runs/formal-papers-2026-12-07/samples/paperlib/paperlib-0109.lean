public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

theorem exists_proper_three_coloring_circulant_shift {a : ℕ} (ha : 2 ≤ a)
    {s : ZMod a} (hs : s ≠ 0) :
    ∃ p : ZMod a → Fin 3, ∀ r : ZMod a, p r ≠ p (r + s) := by
  classical
  have has0 : a • s = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hexL : ∃ L : ℕ, 0 < L ∧ L • s = 0 := ⟨a, by omega, has0⟩
  let L : ℕ := Nat.find hexL
  have hL_pos : 0 < L := (Nat.find_spec hexL).1
  have hL_zero : L • s = 0 := (Nat.find_spec hexL).2
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hL1 : L = 1 := by omega
    rw [hL1, one_nsmul] at hL_zero
    exact hs hL_zero
  have hnsmul_mod : ∀ t : ℕ, (t % L) • s = t • s := fun t ↦ by
    have hL' : (L : ZMod a) * s = 0 := by rwa [← nsmul_eq_mul]
    have hmul : (L * (t / L)) • s = 0 := by
      rw [nsmul_eq_mul, Nat.cast_mul, mul_comm (L : ZMod a), mul_assoc, hL', mul_zero]
    conv_rhs => rw [← Nat.div_add_mod t L, add_nsmul, hmul, zero_add]
  have hzsmul_nat : ∀ k : ℤ, ∃ t : ℕ, t < L ∧ k • s = t • s := fun k ↦ by
    have hL_zpos : (0 : ℤ) < (L : ℤ) := Int.natCast_pos.2 hL_pos
    let t : ℕ := (k % (L : ℤ)).toNat
    have hrem_nn : 0 ≤ k % (L : ℤ) := Int.emod_nonneg k (ne_of_gt hL_zpos)
    have hrem_lt : k % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos k hL_zpos
    have ht_cast : (t : ℤ) = k % (L : ℤ) := Int.toNat_of_nonneg hrem_nn
    refine ⟨t, by omega, ?_⟩
    have hdiv : k = (k / (L : ℤ)) * (L : ℤ) + (t : ℤ) := by
      rw [ht_cast]
      linarith [Int.emod_add_mul_ediv k (L : ℤ)]
    conv_lhs =>
      rw [hdiv, add_zsmul, mul_zsmul, natCast_zsmul, hL_zero, smul_zero, zero_add, natCast_zsmul]
  have hnsmul_inj : ∀ {t₁ t₂ : ℕ}, t₁ < L → t₂ < L → t₁ • s = t₂ • s → t₁ = t₂ := by
    intro t₁ t₂ h1 h2 heq
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exfalso
      have h0 : (t₂ - t₁) • s = 0 := by
        have hadd : (t₂ - t₁) • s + t₁ • s = t₂ • s := by
          rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hlt)]
        rw [heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      exact Nat.find_min hexL (show t₂ - t₁ < L by omega) ⟨by omega, h0⟩
    · rfl
    · exfalso
      have h0 : (t₁ - t₂) • s = 0 := by
        have hadd : (t₁ - t₂) • s + t₂ • s = t₁ • s := by
          rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt hgt)]
        rw [← heq] at hadd
        exact add_right_cancel (hadd.trans (zero_add _).symm)
      exact Nat.find_min hexL (show t₁ - t₂ < L by omega) ⟨by omega, h0⟩
  let rep : ZMod a → ZMod a := fun r ↦ Quotient.out (Quotient.mk (shiftSetoid s) r)
  have hrep_shift : ∀ r : ZMod a, rep (r + s) = rep r := fun r ↦ by
    dsimp only [rep]
    congr 1
    exact Quotient.sound ⟨-1, by simp⟩
  have hex_idx : ∀ r : ZMod a, ∃ t : ℕ, t < L ∧ r = rep r + t • s := fun r ↦ by
    have hrel : (shiftSetoid s).r (rep r) r := Quotient.exact (Quotient.out_eq _)
    rcases hrel with ⟨k, hk⟩
    rcases hzsmul_nat k with ⟨t, ht, hks⟩
    exact ⟨t, ht, hk.trans (congrArg (rep r + ·) hks)⟩
  let idx : ZMod a → ℕ := fun r ↦ Classical.choose (hex_idx r)
  have hidx_lt : ∀ r : ZMod a, idx r < L := fun r ↦ (Classical.choose_spec (hex_idx r)).1
  have hidx_eq : ∀ r : ZMod a, r = rep r + (idx r) • s :=
    fun r ↦ (Classical.choose_spec (hex_idx r)).2
  have hidx_shift : ∀ r : ZMod a, idx (r + s) = (idx r + 1) % L := fun r ↦ by
    have h1 : r + s = rep r + ((idx r + 1) % L) • s := by
      rw [hnsmul_mod, add_nsmul, one_nsmul, ← add_assoc, ← hidx_eq r]
    have h2 : r + s = rep r + (idx (r + s)) • s := by
      rw [← hrep_shift r]; exact hidx_eq (r + s)
    have hsmul : (idx (r + s)) • s = ((idx r + 1) % L) • s := add_left_cancel (h2.symm.trans h1)
    exact hnsmul_inj (hidx_lt (r + s)) (Nat.mod_lt _ hL_pos) hsmul
  refine ⟨fun r ↦
    if Even L then (if Even (idx r) then 0 else 1)
    else if idx r = L - 1 then 2 else if Even (idx r) then 0 else 1, fun r ↦ ?_⟩
  dsimp only
  rw [hidx_shift r]
  exact colorOfMod_ne_next hL2 (hidx_lt r)

end PaperLib.SimpleGraph
end
