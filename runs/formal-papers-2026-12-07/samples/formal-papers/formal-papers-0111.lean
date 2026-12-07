@[expose] public section

open scoped Topology ContDiff RealInnerProductSpace

open Set Filter MeasureTheory Finset

namespace Papers.arxiv_2302_08232

section DiscreteBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem isStationary_discreteAction_iff_discreteEL {N M : ℕ} [NeZero M]
    {L_d : E × E × E → ℝ} {dt dx : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    {u : Fin (N + 1) → ZMod M → E} (hLd : Differentiable ℝ L_d) :
    IsStationaryDiscreteAction L_d dt dx u ↔
      ∀ (i : Fin (N + 1)) (hi0 : 0 < i.1) (hiN : i.1 < N) (j : ZMod M),
        discreteEL L_d u i hi0 hiN j = 0 := by
  constructor
  · intro hstat i hi0 hiN j
    ext v; classical
    let δu : Fin (N + 1) → ZMod M → E := fun i' j' ↦ if i' = i ∧ j' = j then v else 0
    have h0 : ∀ j', δu 0 j' = 0 := fun j' ↦ by
      have hne : (0 : Fin (N + 1)) ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega
      simp [δu, hne]
    have hN : ∀ j', δu (Fin.last N) j' = 0 := fun j' ↦ by
      have hne : Fin.last N ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
      simp [δu, hne]
    have heq := (hasDerivAt_discreteAction dt dx hLd h0 hN).unique (hstat δu h0 hN)
    have hsum_single : (∑ i' : Fin (N - 1), ∑ j' : ZMod M,
        discreteEL L_d u ⟨i'.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i'.2)⟩
          (Nat.succ_pos i'.1) (Nat.add_lt_of_lt_sub i'.2) j'
          (δu ⟨i'.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i'.2)⟩ j')) =
        discreteEL L_d u i hi0 hiN j v := by
      let i0 : Fin (N - 1) := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j]
        · have hi0_eq : (⟨i0.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i0.2)⟩ :
              Fin (N + 1)) = i := by ext; simp only [i0]; omega
          simp only [δu, hi0_eq, and_self, ↓reduceIte]
        · intro j' _ hj'; simp [δu, hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro i' _ hi'
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have hne : (⟨i'.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i'.2)⟩ :
            Fin (N + 1)) ≠ i := by
          intro h; apply hi'; ext; have := congrArg Fin.val h; simp only [i0] at this ⊢; omega
        simp [δu, hne]
      · intro h; exact absurd (Finset.mem_univ i0) h
    rw [hsum_single] at heq
    exact (mul_eq_zero.1 heq).resolve_left (mul_ne_zero hdt hdx)
  · intro hEL δu h0 hN
    have hd := hasDerivAt_discreteAction (u := u) dt dx hLd h0 hN
    have hz : ∀ i : Fin (N - 1), ∀ j : ZMod M,
        discreteEL L_d u ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i.2)⟩
          (Nat.succ_pos i.1) (Nat.add_lt_of_lt_sub i.2) j
          (δu ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_of_lt_pred i.2)⟩ j) = 0 :=
      fun i j ↦ by rw [hEL]; simp
    simpa [hz] using hd

end DiscreteBasic
end Papers.arxiv_2302_08232
end
