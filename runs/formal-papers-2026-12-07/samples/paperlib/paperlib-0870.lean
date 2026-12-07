public section

namespace PaperLib.Dynamics

section GeneralK

theorem IsMaxDiffSol.seqPeriod_eq_two_iff {k : ℕ} (hk : 3 ≤ k) {x : ℕ → ℝ}
    (hx : IsMaxDiffSol k x) :
    Dynamics.seqPeriod x = 2 ↔
      ∃ a > 0, (∀ j : ℕ, x (2 * j) = a ∧ x (2 * j + 1) = 0) ∨
        (∀ j : ℕ, x (2 * j) = 0 ∧ x (2 * j + 1) = a) := by
  constructor
  · intro hp
    have hper : Function.Periodic x 2 := hp ▸ Dynamics.periodic_seqPeriod x
    have hne : x 0 ≠ x 1 := fun heq ↦ by
      have h1 : Function.Periodic x 1 := fun n ↦ by
        rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show j + j + 1 = 2 * j + 1 by omega, show j + j = 2 * j by omega,
            periodic_two_eval_even hper j, periodic_two_eval_odd hper j, heq]
        · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, periodic_two_eval_even hper (j + 1),
            periodic_two_eval_odd hper j, heq]
      have hdvd := Dynamics.seqPeriod_dvd_of_periodic h1; rw [hp] at hdvd; omega
    have hwin_eq : ∀ n : ℕ, seqWindowMax k x n = max (x 0) (max (x 1) 0) := fun n ↦ by
      refine le_antisymm (seqWindowMax_le_iff.mpr ⟨le_max_of_le_right (le_max_right _ _),
        fun j _ _ ↦ by
          rcases Nat.even_or_odd (n + j) with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [hr, show r + r = 2 * r by omega, periodic_two_eval_even hper]; exact le_max_left _ _
          · rw [hr, periodic_two_eval_odd hper]; exact le_max_of_le_right (le_max_left _ _)⟩) ?_
      rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h0' : x (j + j + 2) = x 0 := by
          rw [show j + j + 2 = 2 * (j + 1) by omega, periodic_two_eval_even hper]
        have h1' : x (j + j + 1) = x 1 := by
          rw [show j + j + 1 = 2 * j + 1 by omega, periodic_two_eval_odd hper]
        exact max_le (h0' ▸ le_seqWindowMax (by omega) (by omega))
          (max_le (h1' ▸ le_seqWindowMax (by omega) (by omega)) (seqWindowMax_nonneg _ _ _))
      · have h0' : x (2 * j + 1 + 1) = x 0 := by
          rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, periodic_two_eval_even hper]
        have h1' : x (2 * j + 1 + 2) = x 1 := by
          rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, periodic_two_eval_odd hper]
        exact max_le (h0' ▸ le_seqWindowMax (by omega) (by omega))
          (max_le (h1' ▸ le_seqWindowMax (by omega) (by omega)) (seqWindowMax_nonneg _ _ _))
    have h0 := hx 0; have h1 := hx 1; rw [hwin_eq 0] at h0; rw [hwin_eq 1] at h1
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [zero_add, show m + m = 2 * m by omega, periodic_two_eval_even hper m] at h0
      rw [show 1 + (m + m) = 2 * m + 1 by omega, periodic_two_eval_odd hper m] at h1
      exact False.elim (hne (by linarith))
    · rw [zero_add, periodic_two_eval_odd hper m] at h0
      rcases lt_trichotomy (x 0) (x 1) with hlt | heq | hgt
      · have hx1_pos : 0 < x 1 := by
          by_contra hx1_le; push Not at hx1_le
          have hm0 : max (x 0) (max (x 1) 0) = 0 := by
            rw [max_eq_right hx1_le, max_eq_right (le_trans hlt.le hx1_le)]
          linarith
        have hmax_eq : max (x 0) (max (x 1) 0) = x 1 := by
          rw [max_eq_left hx1_pos.le, max_eq_right hlt.le]
        exact ⟨x 1, hx1_pos, Or.inr fun j ↦ ⟨by rw [periodic_two_eval_even hper j]; linarith,
          periodic_two_eval_odd hper j⟩⟩
      · exact False.elim (hne heq)
      · have hx0_pos : 0 < x 0 := by
          by_contra hx0_le; push Not at hx0_le
          have hm0 : max (x 0) (max (x 1) 0) = 0 := by
            rw [max_eq_right (le_trans hgt.le hx0_le), max_eq_right hx0_le]
          linarith
        have hmax_eq : max (x 0) (max (x 1) 0) = x 0 := max_eq_left (max_le hgt.le hx0_pos.le)
        exact ⟨x 0, hx0_pos, Or.inl fun j ↦ ⟨periodic_two_eval_even hper j,
          by rw [periodic_two_eval_odd hper j]; linarith⟩⟩
  · rintro ⟨a, ha, h_alt⟩
    have hper2 : Function.Periodic x 2 := fun n ↦ by
      rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases h_alt with h | h <;>
          rw [show j + j + 2 = 2 * (j + 1) by omega, show j + j = 2 * j by omega, (h _).1, (h _).1]
      · rcases h_alt with h | h <;>
          rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, (h _).2, (h _).2]
    have hne : x 0 ≠ x 1 := by
      rcases h_alt with h | h
      · rw [show (0 : ℕ) = 2 * 0 by omega, show (1 : ℕ) = 2 * 0 + 1 by omega, (h 0).1, (h 0).2]
        exact ha.ne'
      · rw [show (0 : ℕ) = 2 * 0 by omega, show (1 : ℕ) = 2 * 0 + 1 by omega, (h 0).1, (h 0).2]
        exact ha.ne
    have hpos : 0 < Dynamics.seqPeriod x := by
      have hne_set : {p : ℕ | 0 < p ∧ Function.Periodic x p}.Nonempty := ⟨2, by omega, hper2⟩
      exact (Nat.sInf_mem hne_set).1
    have hne1 : Dynamics.seqPeriod x ≠ 1 :=
      fun h1 ↦ hne ((h1 ▸ Dynamics.periodic_seqPeriod x) 0).symm
    have hle2 := Nat.le_of_dvd (by omega) (Dynamics.seqPeriod_dvd_of_periodic hper2)
    omega

end GeneralK
end PaperLib.Dynamics
end
